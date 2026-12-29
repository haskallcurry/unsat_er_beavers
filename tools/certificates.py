"""Generate the Lean certificates for the four- and five-variable lower bounds.

Run with Python 3.10+ from the repository root. Lean independently checks
the supplied witnesses, including every possible resolution prefix.
"""

from itertools import combinations, product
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

    def resolvents(self, x, y):
        """Ignore tautological resolvents, which have no falsifying assignments."""
        for i, half in enumerate(self.halves):
            a, b = (x, y) if x & half else (y, x)
            if a & half == a and b & half == 0:
                distance = 1 << i
                common = a & (b << distance)
                if common:
                    yield common | (common >> distance)

    def weights(self, faces):
        """Count the fewest decision tree leaves needed on each face."""
        table = {0: 0}
        for x in self.faces:
            if any(x & ~y == 0 for y in faces):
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
        choices = [sum(t) for t in product(*private)]
        valid = {x: sum(1 << j for j, w in enumerate(choices) if (w & x).bit_count() <= 1)
                 for x in self.faces}
        return choices, valid


def groups(cube, inputs, depth):
    """Greedily group prefixes that admit a common packing and weight table."""
    prefixes = {frozenset()}
    for _ in range(depth):
        prefixes |= {
            p | {r} for p in prefixes
            for x, y in combinations(inputs + sorted(p), 2)
            for r in cube.resolvents(x, y)
        }

    def maximal(p):
        return frozenset(x for x in p if not any(
            x != y and x & ~y == 0 for y in p | set(inputs)
        ))

    packings, valid = cube.packings(inputs)

    def feasible(p):
        bits = (1 << len(packings)) - 1
        for x in p:
            bits &= valid[x]
        return bits

    todo = sorted({maximal(p) for p in prefixes},
                  key=lambda p: (-sum(x.bit_count() for x in p), sorted(p)))
    while todo:
        g, rest = todo[0], []
        for p in todo[1:]:
            if p <= g:
                continue
            if feasible(g | p) and cube.weights(inputs + sorted(g | p))[cube.full] > len(inputs):
                g |= p
            else:
                rest.append(p)
        bits = feasible(g)
        table = cube.weights(inputs + sorted(g))
        assert bits and table[cube.full] > len(inputs)
        chosen = packings[(bits & -bits).bit_length() - 1]
        yield [cube.assignment(v) for v in cube.vertices if (chosen >> v) & 1], table
        todo = rest


def chunks(db):
    """Keep Lean number literals below the parser's digit limit."""
    if db < 2**512:
        return hex(db)
    return f"join512 {hex(db % 2**512)} (\n    {chunks(db >> 512)})"


def generate(name, patterns, depth):
    cube = Cube(4)
    inputs = [cube.mask(s) for s in patterns.split()]
    codes = [cube.excluded.index(x) for x in inputs]
    samples = list(groups(cube, inputs, depth))
    db = 0
    pairs = []
    for j, (packing, table) in enumerate(samples):
        rank = 0
        for c, face in enumerate(cube.excluded):
            assert table[face] < 16
            rank |= table[face] << (4*c)
            if table[face] <= 1:
                db |= 1 << (c * len(samples) + j)
        pairs.append(f"({packing},\n    {hex(rank)})")
    data = ",\n   ".join(pairs)
    k = len(inputs)
    path = Path("Beavers", name + ".lean")
    path.write_text(f"""import Beavers.Certificate

/- Generated by tools/certificates.py. The kernel checks the data below.
   Falsifying assignments in order x₃ x₂ x₁ x₀, with * denoting a free bit.
   {patterns} -/
namespace Beavers.Certificate.{name}

def inputs : List Nat := {codes}

def samples : List (List Nat × Nat) :=
  [{data}]

def db : Nat :=
  {chunks(db)}

set_option maxHeartbeats 60000000 in
theorem good : Trusted 4 db samples {k} := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 8192 in
theorem test : verify db samples.length inputs (2^samples.length-1) {depth} = true := by
  decide +kernel

theorem lower : {k + depth} ≤ B 4 {k} :=
  certify good test (by decide +kernel) (by decide +kernel) (by decide) (by decide)

end Beavers.Certificate.{name}
""")
    print(f"{path} uses {len(samples)} witnesses")


if __name__ == "__main__":
    generate("Seven", "0000 00*1 010* *010 1*00 1**1 *11*", 1)
    generate("Eight", "*000 0*01 001* 01*0 *111 10*1 1*10 110*", 3)
