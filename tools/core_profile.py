"""Generate the proposed exact-size bounds for Beavers/CoreProfile.lean.

Run as python3 tools/core_profile.py. The kernel checks the rows against
the inequalities in CoreStep. No part of the proof runs this script.
"""
from profile import MAX_CLAUSES, MAX_VARIABLES, estimate

KNOWN = {(5, 8): 10, (5, 10): 15, (6, 10): 16, (7, 10): 15, (8, 11): 20}


def estimate_core(n, m, rows, caps, fallback):
    if m <= n:
        return 0
    if m == n + 1:
        return n
    if m == n + 2:
        return 2*n - 1
    if (n, m) in KNOWN:
        return KNOWN[n, m]

    def child(i, depth=1):
        # Every nonpivot variable has at least four occurrences.
        if i == 4 and depth == 1:
            return max(rows[n-1][m-i], rows[n-2][m-i])
        costs = rows if i <= 3 else caps
        return costs[n-depth][m-i-(depth-1)]

    small = rows[n-1][m-1] + 2
    collapse = caps[n-2][m-3] + 3
    p = caps[n-1]
    singular = max(min(rows[n-1][m-1] + t, p[max(0, m-t-1)] + p[m-2] + 1)
                   for t in range(3, m+1))
    before = rows[n-2][m-3]
    regular = min(2*before+5, 2*rows[n-3][m-4]+9) if 3*m <= 4*n else 0
    previous = max(rows[n-1][m-1], rows[n-1][m-2])
    balanced = min(2*before+3, previous+3)
    pairs = [(i, j) for i in range(2, m-1) for j in range(2, m-i+1) if i+j >= 5]
    def binary_cost(i, j):
        a = child(i)
        if i == 2:
            # Both signs in the binary occur twice. The other
            # endpoint's opposite occurs at most j times.
            a = min(a, before+j-1)
        branch = a + min(child(j), 1 + child(j, 2)) + 1
        return min(branch, previous+i+1) if j == 2 else branch

    def wide_child(i, j):
        if m-i == 6 and j <= 3:
            return min(6, child(i))
        return child(i)

    binary = max(binary_cost(i, j) for i, j in pairs)
    wide = max((wide_child(i, j) + wide_child(j, i) + 1 for i, j in pairs if (i+j)*n >= 3*m),
               default=0)
    k = min(m-n-1, n)
    linear = 2**k * (n+1-k) - 1
    if m == n + 3:
        linear -= 2
    return min(fallback, linear, max(small, collapse, singular, regular, balanced, binary, wide))


def main():
    old, rows, caps = [], [], []
    for n in range(MAX_VARIABLES+1):
        baseline = [estimate(n, m, old) for m in range(MAX_CLAUSES+1)]
        old.append(baseline)
        if n < 5:
            rows.append(baseline)
            caps.append(baseline)
            continue
        row = [estimate_core(n, m, rows, caps, b) for m, b in enumerate(baseline)]
        cap = []
        for m, b in enumerate(row):
            cap.append(max(caps[n-1][m], b, cap[-1] if cap else 0))
        rows.append(row)
        caps.append(cap)
        print(f"  | {n} => pair [{','.join(map(str, row))}]")
        print(f"              [{','.join(map(str, cap))}]")


if __name__ == "__main__":
    main()
