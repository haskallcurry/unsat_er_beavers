"""Generate hints for the first five to eight resolutions on ten inputs.

Run with Python 3.10+ from the repository root. Lean verifies the
permutations, the prefix search and every packing and rank table.
"""
from functools import reduce
from itertools import combinations, permutations
from operator import and_
from pathlib import Path

from certificates import Search, compact

WORDS = "000** 0*100 *0*01 *011* *100* *1*10 01**1 10**0 1*011 111**"
OUT = Path("Beavers")


def symmetries(cube, patterns=WORDS):
    """Signed permutations of the coordinates preserving the input."""
    words = patterns.split()
    for perm in permutations(range(cube.n)):
        for mask in range(1 << cube.n):
            def act(word):
                return "".join("*" if word[j] == "*" else str(int(word[j]) ^ (mask >> i & 1))
                               for i, j in enumerate(perm))

            if set(map(act, words)) == set(words):
                codes = [2*(cube.n-1-j) + (mask >> i & 1) for i, j in enumerate(perm)][::-1]
                yield codes, {cube.mask(w): cube.mask(act(w)) for w in words}


def orbits(search, actions):
    """The first representative is the first unseen pair of inputs."""
    cube = search.cube
    seen, groups = set(), []
    for x, y in combinations(search.inputs, 2):
        r = cube.resolvent(x, y)
        if r and r not in seen:
            orbit = {cube.resolvent(a[x], a[y]) for a in actions}
            groups.append((r, orbit))
            seen.update(orbit)
    for i, (r, group) in enumerate(groups):
        # Earlier orbits have already been excluded at this point.
        order = cube.excluded.index
        yield r, sorted(group-{r}, key=order) + [
            s for _, g in groups[i+1:] for s in sorted(g, key=order)
        ]


def prefixes(search, cases):
    """Follow Prefix.visit, including all newly enabled first moves."""
    cube = search.cube
    result = set()

    def visit(clauses, moves, depth):
        if not depth:
            result.add(frozenset(r for r in clauses[:5]
                                 if not any(r != t and not r & ~t for t in clauses)))
            return
        for i, r in enumerate(moves):
            new = [s for c in clauses if (s := cube.resolvent(r, c))]
            visit([r]+clauses, new+moves[i+1:], depth-1)

    for r, tail in cases:
        new = [s for c in search.inputs if (s := cube.resolvent(r, c))]
        visit([r]+search.inputs, new+tail, 4)
    return result


def samples(search, cases):
    cube = search.cube
    todo = prefixes(search, cases)
    extra = {p for p in todo if not reduce(and_, map(search.valid.get, p), search.all_choices)}
    yield 10, list(search.cluster(todo-extra, 10))
    for k in (9, 8, 7):
        extra.update({q for p in extra for q in search.successors(p)})
        good = set()
        for p in extra:
            faces = p.union(search.inputs)
            if search.packing(faces, k, cube.full):
                covered = {c for c in cube.faces if any(not c & ~x for x in faces)}
                if cube.weights(covered)[cube.full] > k:
                    good.add(p)
        yield k, list(search.cluster(good, k))
        extra -= good
    assert not extra


def proof_data(name, search, perms, groups):
    """Output packed witnesses and a separate Lean check for every orbit."""
    cube = search.cube
    n = cube.n
    code = cube.excluded.index
    tables = {k: compact(cube, k, entries) for k, entries in groups.items()}
    for k in groups:
        print(f"{len(groups[k])} witnesses with {k} points", flush=True)
    header = f"""import Beavers.Prefix
import Beavers.PackedCertificate

/- Generated hints for the {name} example. -/
namespace Beavers.Certificate.{name}
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

"""
    end = f"\nend Beavers.Certificate.{name}\n"
    body = ""
    for suffix, ks in [("Main", [10]), ("Extra", [9, 8, 7])]:
        if ks[0] in tables:
            data = "".join(tables[k] for k in ks)
            (OUT / f"{name}{suffix}.lean").write_text(header + data.rstrip() + "\n" + end)
            body += f"import Beavers.{name}{suffix}\n"
    body += f"""
namespace Beavers.Certificate.{name}
open Prefix

def inputs : List Nat := {list(map(code, search.inputs))}

"""
    body += "def symmetries : List (List Nat) :=\n  [" + ",\n   ".join(map(str, perms)) + "]\n\n"
    if 9 in groups:
        body += f"""noncomputable def backed := resume {n} db9 {len(groups[9])}
  (resume {n} db8 {len(groups[8])} (fallback db7 {len(groups[7])}))

theorem backed_ok : Covers {n} 9 backed :=
  resume_ok good9 (resume_ok good8 (fallback_ok (by decide) good7))

"""
    else:
        body += f"""def backed := fun (_ _ : List Nat) => false

theorem backed_ok : Covers {n} 9 backed := by
  intro L moves _ _ _ fail
  contradiction

"""
    return body


def write_proof(name, search, perms, cases, groups):
    body = proof_data(name, search, perms, groups)
    n = search.cube.n
    code = search.cube.excluded.index
    end = f"\nend Beavers.Certificate.{name}\n"
    body += f"""noncomputable def check (x : Nat) (moves : List Nat) :=
  testWith {n} db10 {len(groups[10])} backed (x :: inputs) (newMoves {n} x inputs moves)
    (lookup db10 {len(groups[10])} x) 4

set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

"""
    for i, (r, moves) in enumerate(cases):
        body += f"def tail{i} : List Nat := {list(map(code, moves))}\n"
        body += f"theorem check{i} : check {code(r)} tail{i} := by decide +kernel\n\n"
    (OUT / f"{name}Steps.lean").write_text(body.rstrip() + "\n" + end)


def main():
    search = Search(WORDS)
    perms, actions = zip(*symmetries(search.cube))
    cases = list(orbits(search, actions))
    write_proof("FiveTen", search, perms, cases, dict(samples(search, cases)))


if __name__ == "__main__":
    main()
