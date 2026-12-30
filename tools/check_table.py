"""Check the published exact-size table and Lean examples after lake build."""
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from profile import MAX_CLAUSES, MAX_VARIABLES

BOUNDS = Path(".lake/build/bin/bounds")


def run(*args):
    return subprocess.check_output([BOUNDS, *map(str, args)], text=True).strip()


def check_table(readme):
    table = run("--table")
    assert readme.split("| m/n", 1)[1].split("\n\n", 1)[0] == table.removeprefix("| m/n")
    rows = table.splitlines()
    assert len(rows) == MAX_CLAUSES + 1
    assert [s.strip() for s in rows[0][1:-1].split("|")] == ["m/n", *map(str, range(1, MAX_VARIABLES + 1))]
    exact = shown = 0
    for m, row in enumerate(rows[2:], 2):
        label, *cells = (s.strip() for s in row[1:-1].split("|"))
        assert label == str(m) and len(cells) == MAX_VARIABLES
        for n, cell in enumerate(cells, 1):
            result = run(n, m)
            assert bool(cell) == (n < m <= 2**n), (n, m, cell)
            if not cell:
                assert result == f"No minimally UNSAT CNF exists for n = {n}, m = {m}."
                continue
            shown += 1
            lo, *rest = map(int, cell.split("–"))
            assert m-1 <= lo <= 2**n-1
            if rest:
                assert n > 4 and m > 10, (n, m, cell)
                hi, = rest
                assert lo < hi <= 2**n-1
                assert result == f"{lo} ≤ B({n}, {m}) ≤ {hi}"
            else:
                exact += 1
                assert result == f"B({n}, {m}) = {lo}"
    total = (MAX_CLAUSES - 1) * MAX_VARIABLES
    print(f"{shown} feasible cells, {exact} exact, {shown-exact} ranges, {total-shown} blank.")


def check_faces(readme):
    """Match each displayed cube cover to the input of its Lean proof."""
    blocks = re.findall(r"```text\n([01* \n]+)\n```", readme)
    top, bottom = (s.split() for s in blocks[0].splitlines())
    assert len(top) == len(bottom) == 4
    for i, (x, y) in enumerate(zip(top, bottom)):
        assert x.index("*") == i and x.translate(str.maketrans("01", "10")) == y
    assert len({s.replace("*", b) for s in top + bottom for b in "01"}) == 16
    examples = [("Eight", 4), ("NineInput", 5), ("SixNine", 6), ("FiveTenSteps", 5),
                ("SixTenSteps", 6), ("SevenTenSteps", 7)]
    for block, (name, n) in zip(blocks, examples, strict=True):
        faces = block.split()
        assert all(len(s) == n for s in faces)
        codes = [sum(1 << (2*i + int(b == "0")) for i, b in enumerate(reversed(s)) if b != "*")
                 for s in faces]
        lean = Path(f"Beavers/{name}.lean").read_text()
        inputs = re.search(r"def inputs : List Nat := \[([0-9, ]+)\]", lean).group(1)
        assert sorted(codes) == sorted(map(int, inputs.split(","))), name


def check_examples(readme):
    with TemporaryDirectory() as directory:
        example = Path(directory, "Examples.lean")
        example.write_text(re.search(r"```lean\n(.*?)\n```", readme, re.S).group(1) + "\n")
        subprocess.run(["lake", "env", "lean", example], check=True)


if __name__ == "__main__":
    text = Path("README.md").read_text()
    check_table(text)
    check_faces(text)
    check_examples(text)
