"""Generate the six-variable prefix certificates from ten input faces.

The CNF is mu_6_10_5307 in Peitl and Szeider's SMU catalogue,
https://doi.org/10.5281/zenodo.3951546. No catalogue or network
access is needed to regenerate or verify the proof.
"""
from functools import reduce
from operator import and_

from certificates import Search
from five_ten import orbits, prefixes, symmetries, write_proof

WORDS = "****00 **00** *0*1*1 0**11* *11*1* 1*1**1 0010** 1101** 01**01 10**10"


def main():
    search = Search(WORDS)
    cube = search.cube
    perms, actions = zip(*symmetries(cube, WORDS))
    cases = list(orbits(search, actions))
    todo = prefixes(search, cases)
    assert all(reduce(and_, map(search.valid.get, p), search.all_choices) for p in todo)
    entries = list(search.cluster(todo, 10, sampled=True))
    print(f"{len(cases)} orbits, {len(todo)} prefixes", flush=True)
    write_proof("SixTen", search, perms, cases, {10: entries})


if __name__ == "__main__":
    main()
