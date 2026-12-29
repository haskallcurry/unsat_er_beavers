"""Generate compact certificates for rsmu/rsmu_7_10/mu_101.cnf.

The input comes from Peitl and Szeider's catalogue, doi:10.5281/zenodo.3951546.
Neither the catalogue nor a network connection is needed at build time.
"""
from functools import reduce
from operator import and_

from certificates import Search
from five_ten import orbits, prefixes, symmetries, write_proof

WORDS = "*****00 ****0*1 **00*1* 00*1*** *11*1** 1**11** 01***1* *010*** **0*101 1***010"


class CoverSearch(Search):
    """Choose points with disjoint sets of falsified clauses."""

    def __init__(self):
        super().__init__(WORDS)
        self.m = len(self.inputs)
        self.mask = (1 << self.m) - 1
        self.options = []
        for face in self.inputs:
            choices = [(v, sum(1 << j for j, x in enumerate(self.inputs) if x >> v & 1))
                       for v in self.cube.vertices if face >> v & 1]
            self.options.append(sorted(choices, key=lambda p: p[1].bit_count()))
        self.order = sorted(range(self.m),
                            key=lambda i: sum(b.bit_count() == 1 for v, b in self.options[i]))

    def select(self, extra, k):
        def visit(j, used, need, points):
            if need == 0:
                return points
            if (self.mask & ~used).bit_count() < need:
                return None
            i = self.order[j]
            if used >> i & 1:
                return visit(j+1, used, need, points)
            seen = set()
            for v, base in self.options[i]:
                if used & base or (self.mask & ~(used | base)).bit_count() < need-1:
                    continue
                new = base | sum(1 << (self.m+t) for t, x in enumerate(extra) if x >> v & 1)
                if new & used or new in seen:
                    continue
                seen.add(new)
                result = visit(j+1, used | new, need-1, points | (1 << v))
                if result:
                    return result
            return visit(j+1, used | (1 << i), need, points)

        return visit(0, 0, k, 0)

    def refine(self, todo, k):
        # Reuse a packing whenever possible. A missing packing triggers
        # another resolution before trying a certificate one point smaller.
        pool, left = [], set()
        for p in sorted(todo, key=lambda p: (-sum(y.bit_count() for y in p), sorted(p))):
            if not any(all((y & v).bit_count() <= 1 for y in p) for v in pool):
                choice = self.select(p, k)
                if choice:
                    pool.append(choice)
                else:
                    left.add(p)
        return list(self.cluster(todo-left, k, pool=pool)), left


def main():
    search = CoverSearch()
    cube = search.cube
    perms, actions = zip(*symmetries(cube, WORDS))
    cases = list(orbits(search, actions))
    todo = prefixes(search, cases)
    extra = {p for p in todo if not reduce(and_, map(search.valid.get, p), search.all_choices)}
    main_group = list(search.cluster(todo-extra, 10, sampled=True))
    print(f"{len(cases)} orbits, {len(todo)} prefixes, {len(extra)} to refine", flush=True)
    del todo
    groups_by_size = {}
    for k in (10, 9, 8, 7):
        if k < 10:
            extra.update({q for p in extra for q in search.successors(p)})
        groups, extra = search.refine(extra, k)
        if k == 10:
            groups = main_group + groups
        groups_by_size[k] = groups
    assert not extra
    write_proof("SevenTen", search, perms, cases, groups_by_size)


if __name__ == "__main__":
    main()
