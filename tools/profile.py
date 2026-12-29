"""Recompute the proposed rows in Beavers/Profile.lean.

The Lean theorem Small.checked verifies the upper bounds independently.
"""

MAX_CLAUSES = 16
MAX_VARIABLES = 10

CAP = [0, 0, 1, 2, 3]
while len(CAP) <= MAX_CLAUSES:
    CAP.append(2 * CAP[-2] + 1)


def basic(n, m):
    if (n, m) == (4, 7):
        return 8
    if n >= 5 and m == 9:
        return 13
    savings = sum(m + d < 2**n for d in [0, 1, 3, 4])
    return min({7: 9, 8: 11}.get(m, CAP[m]), max(0, 2**n - 1 - savings))


def estimate(n, m, rows):
    bound = basic(n, m)
    if n < 4 or m < 8:
        return bound

    p, q = rows[n - 1], rows[n - 2]
    singular = p[m - 1] + max(min(r, p[m - r] + 1) for r in range(m + 1))
    binary = p[m - 2] + q[m - 3] + 2
    regular = 2 * q[m - 3] + 5 if 3*m <= 4*n else 0
    wide = max((p[i] + p[j] + 1
                for i in range(m - 1) for j in range(m - 1)
                if (i + j)*n + 3*m <= 2*n*m and i + j + 5 <= 2*m), default=0)
    return min(bound, max(p[m], singular, binary, regular, wide))


def main():
    rows = []
    for n in range(MAX_VARIABLES + 1):
        row = [estimate(n, m, rows) for m in range(MAX_CLAUSES + 1)]
        rows.append(row)
        if n >= 4:
            print(f"  | {n} => [{','.join(map(str, row))}]")


if __name__ == "__main__":
    main()
