"""Generate compact certificates for rsmu/rsmu_7_10/mu_101.cnf.

The input comes from Peitl and Szeider's catalogue, doi:10.5281/zenodo.3951546.
Neither the catalogue nor a network connection is needed at build time.
"""
from functools import reduce
from operator import and_
from pathlib import Path

from certificates import Search, compact
from five_ten import orbits, prefixes, symmetries

WORDS = "*****00 ****0*1 **00*1* 00*1*** *11*1** 1**11** 01***1* *010*** **0*101 1***010"
OUT = Path("Beavers")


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
    code = cube.excluded.index
    perms, actions = zip(*symmetries(cube, WORDS))
    cases = list(orbits(search, actions))
    todo = prefixes(search, cases)
    extra = {p for p in todo if not reduce(and_, map(search.valid.get, p), search.all_choices)}
    main_group = list(search.cluster(todo-extra, 10, sampled=True))
    print(f"{len(cases)} orbits, {len(todo)} prefixes, {len(extra)} to refine", flush=True)
    del todo
    tables = {}
    sizes = {}
    for k in (10, 9, 8, 7):
        if k < 10:
            extra.update({q for p in extra for q in search.successors(p)})
        groups, extra = search.refine(extra, k)
        if k == 10:
            groups = main_group + groups
        print(f"{len(groups)} witnesses with {k} points", flush=True)
        tables[k] = compact(cube, k, groups)
        sizes[k] = len(groups)
    assert not extra
    header = """import Beavers.Prefix
import Beavers.PackedCertificate

/- Generated hints for the SevenTen example. -/
namespace Beavers.Certificate.SevenTen
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

"""
    end = "\nend Beavers.Certificate.SevenTen\n"
    for name, ks in [("Main", [10]), ("Extra", [9, 8, 7])]:
        data = "".join(tables[k] for k in ks)
        (OUT / f"SevenTen{name}.lean").write_text(header + data.rstrip() + "\n" + end)
    body = """import Beavers.SevenTenMain
import Beavers.SevenTenExtra

namespace Beavers.Certificate.SevenTen
open Prefix

"""
    body += f"def inputs : List Nat := {list(map(code, search.inputs))}\n\n"
    body += "def symmetries : List (List Nat) :=\n  [" + ",\n   ".join(map(str, perms)) + "]\n\n"
    body += f"""noncomputable def backed := resume 7 db9 {sizes[9]}
  (resume 7 db8 {sizes[8]} (fallback db7 {sizes[7]}))

theorem backed_ok : Covers 7 9 backed :=
  resume_ok good9 (resume_ok good8 (fallback_ok (by decide) good7))

noncomputable def check (x : Nat) (moves : List Nat) :=
  testWith 7 db10 {sizes[10]} backed (x :: inputs) (newMoves 7 x inputs moves)
    (lookup db10 {sizes[10]} x) 4

set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

"""
    for i, (r, moves) in enumerate(cases):
        body += f"def tail{i} : List Nat := {list(map(code, moves))}\n"
        body += f"theorem check{i} : check {code(r)} tail{i} := by decide +kernel\n\n"
    (OUT / "SevenTenSteps.lean").write_text(body.rstrip() + "\n" + end)


if __name__ == "__main__":
    main()
