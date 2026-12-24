#!/usr/bin/env python3
"""Write paper/table.tex, the complete geometric data, from data/."""
from pathlib import Path

HERE = Path(__file__).resolve().parent
DATA = HERE.parent / "data"


def rows(name):
    return [l.split() for l in (DATA / name).read_text().splitlines() if not l.startswith("#")]


table = [[str(k)] + r for k, r in enumerate(rows("contacts.txt"))]
table += [["", r[0], "--"] + r[1:] for r in rows("extra_patches.txt")]
half = (len(table) + 1) // 2
block = r"r@{\quad}r@{\ \ }r@{\quad}r@{\ \ }r@{\ \ }r@{\quad}r@{\ \ }r@{\ \ }r"
out = [r"\begin{tabular}{@{}" + block + r"@{\qquad\quad}" + block + r"@{}}"]
head = r"no. & $i$ & $j$ & $x_1$ & $x_2$ & $x_3$ & $n_1$ & $n_2$ & $n_3$"
out.append(head + " & " + head + r"\\ \hline\rule{0pt}{8.5pt}")
for k in range(half):
    cells = table[k] + (table[k + half] if k + half < len(table) else [""] * 9)
    out.append(" & ".join("$%s$" % c if c not in ("", "--") else c for c in cells) + r"\\")
out.append(r"\end{tabular}")
(HERE / "table.tex").write_text("\n".join(out) + "\n")
