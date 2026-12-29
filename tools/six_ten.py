"""Generate the six-variable prefix certificates from ten input faces.

The CNF is mu_6_10_5307 in Peitl and Szeider's SMU catalogue,
https://doi.org/10.5281/zenodo.3951546. No catalogue or network
access is needed to regenerate or verify the proof.
"""
from functools import reduce
from operator import and_
from pathlib import Path

from certificates import Search, render
from five_ten import orbits, prefixes, symmetries

WORDS = "****00 **00** *0*1*1 0**11* *11*1* 1*1**1 0010** 1101** 01**01 10**10"
OUT = Path("Beavers")
HEADER = """import Beavers.Prefix
import Beavers.Check

/- Generated hints for the SixTen example. -/
namespace Beavers.Certificate.SixTen

"""
END = "\nend Beavers.Certificate.SixTen\n"


def main():
    search = Search(WORDS)
    cube = search.cube
    code = cube.excluded.index
    perms, actions = zip(*symmetries(cube, WORDS))
    cases = list(orbits(search, actions))
    todo = prefixes(search, cases)
    assert all(reduce(and_, map(search.valid.get, p), search.all_choices) for p in todo)
    entries = list(search.cluster(todo, 10, sampled=True))
    print(f"{len(cases)} orbits, {len(todo)} prefixes, {len(entries)} witnesses")
    table = render(cube, 10, entries, heartbeats=600000000, depth=36000)
    (OUT / "SixTenMain.lean").write_text(HEADER + table + END)
    body = """import Beavers.SixTenMain

/- The search checks each orbit of first moves. -/
namespace Beavers.Certificate.SixTen
open Prefix

"""
    body += f"def inputs : List Nat := {list(map(code, search.inputs))}\n\n"
    body += "def symmetries : List (List Nat) :=\n  [" + ",\n   ".join(map(str, perms)) + "]\n\n"
    body += """def backed := fun (_ _ : List Nat) => false

theorem backed_ok : Covers 6 9 backed := by
  intro L moves _ _ _ fail
  contradiction

def check (x : Nat) (moves : List Nat) :=
  testWith 6 db10 samples10.length backed (x :: inputs) (newMoves 6 x inputs moves)
    (lookup db10 samples10.length x) 4

set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

"""
    for i, (r, moves) in enumerate(cases):
        body += f"def tail{i} : List Nat := {list(map(code, moves))}\n"
        body += f"theorem check{i} : check {code(r)} tail{i} := by decide +kernel\n\n"
    (OUT / "SixTenSteps.lean").write_text(body.rstrip() + "\n" + END)


if __name__ == "__main__":
    main()
