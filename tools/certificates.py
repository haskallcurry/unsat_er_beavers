"""Generate the Lean certificates for the small lower bounds.

Run with Python 3.10+ from the repository root. Lean independently checks
the supplied witnesses, including every possible resolution prefix.
"""

from functools import cache
from itertools import combinations, product
from math import prod
from pathlib import Path


class Cube:
    """A face is a set of assignments falsifying a clause, stored as a bit mask."""

    def __init__(self, n):
        self.n = n
        self.vertices = range(2**n)
        self.full = (1 << len(self.vertices)) - 1
        self.halves = [sum(1 << v for v in self.vertices if (v >> i) & 1)
                       for i in range(n)]
        self.faces = [self.full]
        for half in self.halves:
            self.faces += ([x & half for x in self.faces] +
                           [x & ~half for x in self.faces])
        self.faces.sort(key=int.bit_count)
        self.splits = {x: [(x & h, x & ~h) for h in self.halves if x & h and x & ~h]
                       for x in self.faces}
        self.excluded = [sum(1 << v for v in self.vertices if not self.assignment(v) & c)
                         for c in range(4**n)]

    def assignment(self, v):
        """One bit per signed literal, with positive literals at odd indices."""
        return sum(1 << (2*i + ((v >> i) & 1)) for i in range(self.n))

    def mask(self, pattern):
        return sum(1 << v for v in self.vertices if all(
            c == '*' or c == b for c, b in zip(pattern, f"{v:0{self.n}b}", strict=True)
        ))

    @cache
    def resolvent(self, x, y):
        """Ignore tautological resolvents, which have no falsifying assignments."""
        for i, half in enumerate(self.halves):
            a, b = (x, y) if x & half else (y, x)
            if a & half == a and b & half == 0:
                distance = 1 << i
                common = a & (b << distance)
                if common:
                    return common | (common >> distance)
        return 0

    def weights(self, covered):
        """Count decision tree leaves, starting with all one-leaf faces."""
        table = {0: 0}
        for x in self.faces:
            if x in covered:
                table[x] = 1
            else:
                table[x] = min(table[a] + table[b] for a, b in self.splits[x])
        return table

    def packings(self, inputs):
        """Bit masks of compatible choices of one private vertex per input."""
        private = [
            [1 << v for v in self.vertices if (x >> v) & 1
             and sum((y >> v) & 1 for y in inputs) == 1]
            for x in inputs
        ]
        size = prod(map(len, private))
        if self.n < 6 or size <= 8192:
            choices = [sum(t) for t in product(*private)]
        else:
            # At six variables there are nearly two million choices.
            # Sample by stepping through the mixed-radix indices. Lean
            # checks coverage, so this heuristic cannot weaken the result.
            def choose(i):
                w = 0
                for p in reversed(private):
                    i, j = divmod(i, len(p))
                    w |= p[j]
                return w

            choices = [choose(7919 * i % size) for i in range(8192)]
        return choices, self.compatible(choices)

    def compatible(self, choices):
        return {x: sum(1 << j for j, w in enumerate(choices) if (w & x).bit_count() <= 1)
                for x in self.faces}


class Search:
    """Find families of prefixes admitting the same packing and weights."""

    def __init__(self, patterns):
        words = patterns.split()
        self.cube = Cube(len(words[0]))
        self.inputs = [self.cube.mask(s) for s in words]
        self.choices, self.valid = self.cube.packings(self.inputs)
        self.all_choices = (1 << len(self.choices)) - 1

    def successors(self, p):
        # Subsumption is only a heuristic in the generator. The formal
        # prefix checker does not require the generator to be exhaustive.
        for x, y in combinations(self.inputs + sorted(p), 2):
            r = self.cube.resolvent(x, y)
            if r and all(r & ~z for z in self.inputs) and all(r & ~z for z in p):
                yield frozenset([r] + [z for z in p if z & ~r])

    def packing(self, faces, k, vertices):
        """Select k vertices, with no two lying in a common face."""
        if k == 0:
            return []
        while vertices.bit_count() >= k:
            v = vertices & -vertices
            rest = vertices ^ v
            for f in faces:
                if f & v:
                    rest &= ~f
            tail = self.packing(faces, k-1, rest)
            if tail is not None:
                return [self.cube.assignment(v.bit_length()-1)] + tail
            vertices ^= v
        return None

    def cluster(self, prefixes, k, *, sampled=False, pool=None):
        # For k = m a bit-vector test suffices to find a packing. At k = m-1
        # only a few prefixes remain, so use the general backtracking search.
        cube = self.cube
        valid = self.valid if pool is None else cube.compatible(pool)
        mask = self.all_choices if pool is None else (1 << len(pool)) - 1
        todo = sorted(prefixes, key=lambda p: (-sum(x.bit_count() for x in p), sorted(p)))
        subs = {x: {y for y in cube.faces if y & ~x == 0} for x in cube.faces}
        while todo:
            faces = set(self.inputs)
            covered = set().union(*(subs[x] for x in self.inputs))
            bits, rest, failed = mask, [], set()
            for p in todo:
                if p <= covered:
                    continue
                extra = p - covered
                test = bits
                if k == len(self.inputs) or pool is not None:
                    for x in extra:
                        test &= valid[x]
                else:
                    test = self.packing(faces | extra, k, cube.full)
                if not test or extra in failed:
                    rest.append(p)
                    continue
                extended = covered.union(*(subs[x] for x in extra))
                if cube.weights(extended)[cube.full] <= k:
                    # Adding more faces can only decrease the optimum.
                    failed.add(extra)
                    rest.append(p)
                    continue
                faces |= extra
                covered = extended
                bits = test
            assert len(rest) < len(todo)
            if pool is not None:
                choice = pool[(bits & -bits).bit_length() - 1]
                points = [cube.assignment(v) for v in cube.vertices if choice >> v & 1]
            elif sampled:
                assert k == len(self.inputs) and bits
                choice = self.choices[(bits & -bits).bit_length() - 1]
                points = [cube.assignment((choice & x).bit_length() - 1)
                          for x in reversed(self.inputs)]
            else:
                points = self.packing(faces, k, cube.full)
            yield points, cube.weights(covered)
            todo = rest

    def groups(self, depth):
        prefixes = {frozenset()}
        for _ in range(depth):
            prefixes.update({q for p in prefixes for q in self.successors(p)})

        def feasible(p):
            bits = self.all_choices
            for f in p:
                bits &= self.valid[f]
            return bits

        m = len(self.inputs)
        extra = {p for p in prefixes if not feasible(p)}
        main = list(self.cluster(prefixes - extra, m))
        extra.update({q for p in extra for q in self.successors(p)})
        return main, list(self.cluster(extra, m-1))


class CoverSearch(Search):
    """Choose points with disjoint sets of falsified clauses."""

    def __init__(self, patterns):
        super().__init__(patterns)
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


def compact(cube, k, samples):
    """Specify only the maximal faces of weight one. Lean reconstructs
    the weights from these and checks the resulting inequalities."""
    if not samples:
        return f"""def samples{k} : List (List Nat × Nat) := []
def db{k} : Nat := 0
theorem good{k} : Trusted {cube.n} db{k} samples{k} {k} := Prefix.unused _ _

"""
    codes = {f: i for i, f in enumerate(cube.excluded)}
    snippets = []
    for points, table in samples:
        assert len(points) == k and table[cube.full] > k
        seeds = []
        for face in reversed(cube.faces):
            if table[face] == 1 and all(face & ~x for x in seeds):
                seeds.append(face)
        snippets.append(f"({points},\n    {list(map(codes.get, seeds))})")
    data = "[\n  " + ",\n  ".join(snippets) + "]"
    return f"""def hints{k} : List Packed.Hint := {data}
noncomputable def samples{k} := Packed.samples {cube.n} hints{k}
noncomputable def db{k} := Packed.database {cube.n} hints{k}

theorem good{k} : Trusted {cube.n} db{k} samples{k} {k} := Packed.verify_ok (by decide +kernel)

"""


def generate(name, patterns, depth):
    search = Search(patterns)
    cube = search.cube
    n, m = cube.n, len(search.inputs)
    codes = [cube.excluded.index(x) for x in search.inputs]
    main, extra = search.groups(depth)
    print(f"{name} uses {len(main)} main and {len(extra)} additional witnesses", flush=True)
    header = f"""import Beavers.Prefix
import Beavers.PackedCertificate

/- Generated by tools/certificates.py. The kernel checks the data below.
   Falsifying assignments in descending variable order with * for free bits.
   {patterns} -/
namespace Beavers.Certificate.{name}
set_option maxHeartbeats 80000000
set_option maxRecDepth 16000

"""
    end = f"end Beavers.Certificate.{name}\n"
    if name == "Nine":
        # The paired assignments used for the extra ER step are in NineInput.
        for k, groups in [(m, main), (m-1, extra)]:
            Path("Beavers", f"Nine{k}.lean").write_text(header + compact(cube, k, groups) + end)
        return
    if name == "SixNine":
        assert not extra
        body = compact(cube, m, main) + compact(cube, m-1, extra)
        Path("Beavers/SixNineData.lean").write_text(header + body + end)
        return
    body = f"def inputs : List Nat := {codes}\n\n"
    body += compact(cube, m, main) + compact(cube, m-1, extra)
    body += f"""private theorem searched : Prefix.test {n} db{m} samples{m}.length db{m-1} samples{m-1}.length
    inputs (Prefix.allMoves {n} inputs) (2^samples{m}.length - 1) {depth} := by decide +kernel

theorem lower : {m+depth} ≤ B {n} {m} :=
  Prefix.certify good{m} good{m-1} searched (by decide +kernel) (by decide +kernel)
    rfl (by decide) (by decide) (Or.inl (by decide))

"""
    Path("Beavers", f"{name}.lean").write_text(header + body + end)


if __name__ == "__main__":
    generate("Seven", "0000 00*1 010* *010 1*00 1**1 *11*", 1)
    generate("Eight", "*000 0*01 001* 01*0 *111 10*1 1*10 110*", 3)
    generate("FourNine", "000* 0010 *011 *100 01*1 0110 10*0 1*01 111*", 2)
    generate("FourTen", "000* 0010 *011 0100 01*1 *110 10*0 1001 110* 1111", 1)
    generate("FiveEight", "00*** 01000 **001 *1*10 ***11 *110* 1*0*0 101**", 2)
    generate("Nine", "01*** 00*00 **001 *001* *01*1 **110 1*0*0 11*11 1*10*", 4)
    generate("SixNine", "01**** *0*00* *00**0 **0*11 ***101 001*** 11*0** 1**1*0 1*1*1*", 4)
