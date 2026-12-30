"""Generate the six-variable prefix certificates from ten input faces.

The CNF is mu_6_10_5307 in Peitl and Szeider's SMU catalogue,
https://doi.org/10.5281/zenodo.3951546. No catalogue or network
access is needed to regenerate or verify the proof.
"""
from functools import reduce
from operator import and_

from certificates import CoverSearch
from five_ten import OUT, orbits, proof_data, symmetries

WORDS = "****00 **00** *0*1*1 0**11* *11*1* 1*1**1 0010** 1101** 01**01 10**10"


def collect(search, cases):
    """Stream six-step prefixes, growing the shared witness tables as needed.

    Each entry holds a downward-closed set of faces of weight one and the
    mask of packings still valid for all those faces. The reverse index
    'fits' lets the usual case skip all but one bit operation per last move.
    """
    cube = search.cube
    subs = {x: {y for y in cube.faces if y & ~x == 0} for x in cube.faces}
    base = set().union(*(subs[x] for x in search.inputs))
    tables = []
    fits = dict.fromkeys(cube.faces, 0)
    extra = set()

    def extend(steps):
        choices = reduce(and_, map(search.valid.get, steps))
        if not choices:
            extra.add(frozenset(steps))
            return
        added = set().union(*(subs[x] for x in steps))
        # Try a new table last, so existing certificates are reused.
        for i, (covered, bits) in enumerate(tables + [(base, search.all_choices)]):
            if not choices & bits:
                continue
            union = covered | added
            if cube.weights(union)[cube.full] <= 10:
                continue
            if i == len(tables):
                tables.append((union, bits & choices))
                for x in union:
                    fits[x] |= 1 << i
            else:
                tables[i] = union, bits & choices
                for x in union - covered:
                    fits[x] |= 1 << i
            return
        raise ValueError("no ten-point certificate for this prefix")

    def moves_from(r, clauses):
        return [s for c in clauses if (s := cube.resolvent(r, c))]

    def visit(clauses, moves, depth):
        if not depth:
            steps = clauses[:5]
            mask = reduce(and_, map(fits.get, steps))
            for x in moves:
                if not mask & fits[x]:
                    extend([x] + steps)
                    mask = reduce(and_, map(fits.get, steps))
            return len(moves)
        total = 0
        for i, r in enumerate(moves):
            pending = moves_from(r, clauses) + moves[i+1:]
            total += visit([r] + clauses, pending, depth-1)
        if depth == 2:
            # Prefix.batches splits after the second and third moves.
            costs[-1].append(total)
        return total

    costs = []
    for r, tail in cases:
        costs.append([])
        visit([r] + search.inputs, moves_from(r, search.inputs) + tail, 4)
    print(f"{sum(map(sum, costs))} prefixes, {len(extra)} distinct sets to refine")
    groups = {}
    for k in (10, 9, 8, 7):
        if k < 10:
            extra.update({q for p in extra for q in search.successors(p)})
        groups[k], extra = search.refine(extra, k)
    assert not extra
    for covered, bits in tables:
        choice = search.choices[(bits & -bits).bit_length() - 1]
        points = [cube.assignment(v) for v in cube.vertices if choice >> v & 1]
        groups[10].append((points, cube.weights(covered)))
    return costs, groups


def slices(costs, limit=17000):
    """Bound peak memory per kernel check by splitting large visits."""
    start = total = 0
    for i, weight in enumerate(costs):
        if total and total + weight > limit:
            yield start, i, total
            start = i
            total = 0
        total += weight
    yield start, len(costs), total


def write(search, perms, cases, costs, groups):
    size = len(groups[10])
    code = search.cube.excluded.index
    body = "import Beavers.PrefixBatch\n" + proof_data("SixTen", search, perms, groups)
    body += f"""noncomputable def start (x : Nat) (moves : List Nat) : Job :=
  ⟨x :: inputs, newMoves 6 x inputs moves, lookup db10 {size} x, 5⟩

noncomputable def work (x : Nat) (moves : List Nat) := batches 6 db10 {size} (start x moves)
noncomputable def run := Job.run 6 db10 {size} backed

"""
    end = "\nend Beavers.Certificate.SixTen\n"
    parts = [[] for _ in range(16)]
    load = [0] * len(parts)
    checks = ""
    for i, (r, tail) in enumerate(cases):
        x = code(r)
        body += f"def tail{i} : List Nat := {list(map(code, tail))}\n"
        body += f"noncomputable def jobs{i} := work {x} tail{i}\n\n"
        checks += f"""theorem check{i} : afterFirst 6 db10 {size} 5 backed inputs {x} tail{i} := by
  apply batches_ok (j := start {x} tail{i}) 6 db10 {size} backed
  change jobs{i}.all run = true
  rw [← @List.drop_zero _ jobs{i}]
"""
        for j, (a, b, weight) in enumerate(slices(costs[i])):
            k = load.index(min(load))
            parts[k].append(f"theorem sub{i}_{j} : ((jobs{i}.drop {a}).take {b-a}).all run "
                            ":= by decide +kernel\n")
            load[k] += weight
            checks += f"  refine check_slice sub{i}_{j} ?_\n"
        checks += "  decide +kernel\n\n"
    (OUT / "SixTenSteps.lean").write_text(body.rstrip() + "\n" + end)
    folder = OUT / "SixTenChecks"
    folder.mkdir(exist_ok=True)
    head = """import Beavers.SixTenSteps

/- Prefix checks generated by tools/six_ten.py. -/
namespace Beavers.Certificate.SixTen
set_option Elab.async false
set_option maxHeartbeats 600000000
set_option maxRecDepth 32000

"""
    imports = ""
    for k, entries in enumerate(parts):
        imports += f"import Beavers.SixTenChecks.Part{k:02d}\n"
        (folder / f"Part{k:02d}.lean").write_text(head + "".join(entries) + end)
    imports += """import Beavers.Orbits

/- Combine all slices and check the end of each list. Generated by tools/six_ten.py. -/
namespace Beavers.Certificate.SixTen
open Prefix
set_option maxRecDepth 32000
set_option maxHeartbeats 600000000

"""
    (OUT / "SixTenChecks.lean").write_text(imports + checks.rstrip() + "\n" + end)


def main():
    search = CoverSearch(WORDS)
    perms, actions = zip(*symmetries(search.cube, WORDS))
    cases = list(orbits(search, actions))
    costs, groups = collect(search, cases)
    write(search, perms, cases, costs, groups)


if __name__ == "__main__":
    main()
