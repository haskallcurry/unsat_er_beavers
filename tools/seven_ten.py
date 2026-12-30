"""Generate compact certificates for rsmu/rsmu_7_10/mu_101.cnf.

The input comes from Peitl and Szeider's catalogue, doi:10.5281/zenodo.3951546.
Neither the catalogue nor a network connection is needed at build time.
"""
from functools import reduce
from operator import and_

from certificates import CoverSearch
from five_ten import orbits, prefixes, symmetries, write_proof

WORDS = "*****00 ****0*1 **00*1* 00*1*** *11*1** 1**11** 01***1* *010*** **0*101 1***010"


def main():
    search = CoverSearch(WORDS)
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
