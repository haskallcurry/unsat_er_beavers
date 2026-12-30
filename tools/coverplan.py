"""Build signed coordinate changes and run the ten-clause hint search."""

from concurrent.futures import ThreadPoolExecutor
from itertools import permutations
import os
import subprocess

from coverlib import indices


def compile_search(dim, exe):
    subprocess.run([os.environ.get("CXX", "c++"), "-std=c++20", "-O3",
                    f"-DDIM={dim}", "tools/cover_search.cpp", "-o", exe], check=True)


def actions(cube, prefix):
    """Match columns agreeing up to sign, allowing permutations of the faces."""
    dim = cube.dim
    axes = range(dim)

    def columns(rows):
        return [tuple((a >> j & 1) - (a >> (dim+j) & 1) for a in rows) for j in axes]

    def key(x):
        return max(x, tuple(-v for v in x))

    old = columns(prefix)
    target = [key(x) for x in old]
    groups = [(k, [i for i in axes if target[i] == k]) for k in sorted(set(target))]
    for perm in permutations(prefix):
        if any(a.bit_count() != b.bit_count() for a, b in zip(prefix, perm)):
            continue
        new = columns(perm)
        keys = [key(x) for x in new]
        if sorted(keys) == sorted(target):
            yield [(not any(k), out, [(j, k != new[j]) for j in axes if keys[j] == k],
                    [old[i] != k for i in out]) for k, out in groups]


def change(dim, action, c):
    """Return a canonical image and a packed signed coordinate change."""
    perm = [0]*dim
    signs = code = 0
    for free, out, choices, inv in action:
        values = []
        for j, r in choices:
            v = (c >> (j+dim*r) & 1) - (c >> (j+dim*(1-r)) & 1)
            if free and v == -1:
                r, v = True, 1
            values.append((v, j, r))
        values.sort(key=lambda x: (-abs(x[0]), x[0]))
        for i, b, (v, j, r) in zip(out, inv, values, strict=True):
            perm[i] = j
            if r ^ b:
                signs |= 1 << i
            if v:
                code |= 1 << (i+dim*((v < 0) ^ b))
    return code, sum(v << (3*i) for i, v in enumerate(perm)) + (signs << 21)


def choices(cube, prefix, wide=False):
    live, avail = cube.vertices, (1 << len(cube.codes)) - 1
    if wide:
        avail &= ~((1 << (2*cube.dim*(cube.dim-1))) - 1)
    for c in prefix:
        i = cube.slot[c]
        live &= ~cube.faces[i]
        avail &= cube.allow[i]
    acts = list(actions(cube, prefix))
    table = {i: min(change(cube.dim, a, cube.codes[i]) for a in acts)
             for i in indices(avail) if cube.faces[i] & live}
    sets = {}
    for v in indices(live):
        images = frozenset(table[i][0] for i in indices(cube.through[v] & avail))
        sets.setdefault(images, v)
    return avail, table, sets


def run(exe, jobs, prefixes, estimate, wide=False):
    """Batch many prefixes in one invocation to amortize table construction."""
    def task(part):
        inputs = "".join(" ".join(map(str, [len(p), *p])) + "\n" for p in part)
        cmd = [exe, "--estimate" if estimate else "--prove"]
        if wide:
            cmd.append("--wide")
        lines = subprocess.check_output(cmd, input=inputs, text=True).splitlines()
        return dict(zip(part, lines, strict=True))

    result = {}
    with ThreadPoolExecutor(jobs) as pool:
        for batch in pool.map(task, [prefixes[j::jobs] for j in range(jobs)]):
            result.update(batch)
    return result


def move_stream(cube, avail, table, v, children):
    moves = 1
    for i in reversed(list(indices(cube.through[v] & avail))):
        assert table[i][0] in children
        moves = (moves << 28) | table[i][1]
    return moves
