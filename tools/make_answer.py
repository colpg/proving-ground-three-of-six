#!/usr/bin/env python3
"""make_answer.py rows_NN [OUT_FILE]

Writes an answer to the problem rows_NN of this goal: the chunk NN of the table passes the check.

Nothing has to be found for such a problem: Lean's kernel runs the check on every row. But one evaluation of a whole
chunk is slow, because the kernel's work grows faster than the number of rows in one theorem. So the answer this writes
has one small theorem for each block of the chunk, each closed by `by decide +kernel`, and one theorem that joins them
without evaluating anything again.

It reads the chunk from Tap/Rows/RNN.lean of this repository and writes to OUT_FILE, or prints. Standard library only.
Judge the file with the goal's own tools before you send it, or send it as a trial."""
import os, re, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
m = re.fullmatch(r"rows_(\d\d)", sys.argv[1] if len(sys.argv) > 1 else "")
assert m, "usage: make_answer.py rows_NN [OUT_FILE]"
nn = m.group(1); text = open(os.path.join(ROOT, "Tap", "Rows", "R%s.lean" % nn), encoding="utf-8").read()
body = text[text.index("def rows%s : List (List Nat) := [" % nn):]
blocks = [[int(x) for x in b.split(",")] for b in re.findall(r"\[([0-9, ]+)\]", body)]
said = re.search(r"Rows (\d+) to (\d+) of the table", text)
assert blocks and all(blocks) and said and sum(map(len, blocks)) == int(said.group(2)) - int(said.group(1)) + 1, "the rows read are not the rows the file says it holds"
out = ["import Tap.Statements", "", "open Circuits", ""]
out += ["private theorem b%d : blockFree [%s] = true := by decide +kernel" % (i, ", ".join(map(str, b))) for i, b in enumerate(blocks)]
out += ["", "theorem Tap.rows_%s : Tap.rows_%s.Statement := by" % (nn, nn), "  show rows%s.all blockFree = true" % nn,
        "  simp only [rows%s, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]" % nn,
        "  exact ⟨%s⟩" % ", ".join("b%d" % i for i in range(len(blocks))), ""]
answer = "\n".join(out)
if len(sys.argv) > 2: open(sys.argv[2], "w", encoding="utf-8").write(answer)
else: sys.stdout.write(answer)
sys.stderr.write("rows_%s: %d rows in %d blocks, %d bytes\n" % (nn, sum(map(len, blocks)), len(blocks), len(answer.encode("utf-8"))))
