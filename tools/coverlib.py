"""Common clause codes and tables for the signed cube searches."""


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def word(pattern):
    return sum(1 << (i + len(pattern)*(b == "0"))
               for i, b in enumerate(reversed(pattern)) if b != "*")


def roots(dim):
    """A binary and two companions up to permutations and sign changes."""
    n = dim-2
    for r in range(1, n+1):
        for x in range(r+1):
            for y in range(r+1-x):
                for z in range(n-r+1):
                    if 1 <= x+y+z <= r:
                        yield [word("00" + "*"*n), word("01" + "0"*r + "*"*(n-r)),
                               word("10" + "0"*x + "1"*y + "*"*(r-x-y) + "0"*z + "*"*(n-r-z))]


class Cube:
    """One bit per vertex for faces, one bit per clause for candidate sets."""

    def __init__(self, dim):
        self.dim = dim
        n = 1 << dim
        self.vertices = (1 << n) - 1
        self.halves = [sum(1 << v for v in range(n) if (v >> i) & 1) for i in range(dim)]
        self.codes = sorted((x for x in range(n*n) if not x & (x >> dim) and x.bit_count() >= 2),
                            key=int.bit_count)
        self.slot = {x: i for i, x in enumerate(self.codes)}
        self.faces = [self.face(c) for c in self.codes]
        self.through = [sum(1 << i for i, m in enumerate(self.faces) if m >> v & 1)
                        for v in range(n)]
        self.literals = [sum(1 << i for i, c in enumerate(self.codes) if c >> j & 1)
                         for j in range(2*dim)]
        self.allow = []
        for x in self.codes:
            opposite = (x >> dim) | ((x % n) << dim)
            # If two faces intersect, each must retain private points spanning
            # every free coordinate when the other face is removed.
            self.allow.append(sum(1 << i for i, y in enumerate(self.codes)
                                  if opposite & y or
                                  (x & ~y).bit_count() >= 2 and (y & ~x).bit_count() >= 2))

    def face(self, c):
        points = self.vertices
        for i, half in enumerate(self.halves):
            if c >> i & 1:
                points &= half
            if c >> (self.dim+i) & 1:
                points &= ~half
        return points


def chunks(value):
    """Balanced tree of small hexadecimal numerals."""
    if value.bit_length() <= 1024:
        return hex(value)
    size = ((value.bit_length() + 2047) // 2048) * 1024
    low = chunks(value % (1 << size))
    high = chunks(value >> size)
    return f"combine {size} ({low}) (\n  {high})"


def pack(values, bits):
    return chunks(sum(x << (i*bits) for i, x in enumerate(values)))
