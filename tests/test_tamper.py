#!/usr/bin/env python3
"""Both checkers must reject the nine geometry and certificate changes. Only the Python checker reads the
loosening list and must reject its reversed motion. usage: test_tamper.py path/to/check_c"""
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
FILES = ("bodies.txt", "contacts.txt", "separations.txt", "certificate.txt", "loosening.txt",
         "extra_patches.txt")


def verdicts(folder):
    py = subprocess.run([sys.executable, "-B", str(ROOT / "verify/check.py"), str(folder)], capture_output=True, text=True)
    c = subprocess.run([sys.argv[1], str(folder)], capture_output=True, text=True)
    return [r.returncode == 0 and "ACCEPTED" in r.stdout for r in (py, c)]


def edit(name, old_row, change):
    """Apply change to the token list of data row number old_row."""
    def run(folder):
        path = folder / name
        rows = path.read_text().splitlines()
        data = [k for k, r in enumerate(rows) if not r.startswith("#")]
        new = change(rows[data[old_row]].split())
        rows[data[old_row]] = None if new is None else " ".join(new)
        path.write_text("\n".join(r for r in rows if r is not None) + "\n")
    return run


def move_patch_point(folder):
    """Shift a corner of the first contact patch by one unit in one of its two bodies."""
    row = next(r for r in (folder / "contacts.txt").read_text().splitlines() if not r.startswith("#"))
    i, _, x1, x2, x3, _, n2, n3 = map(int, row.split())
    corner = "%d %d %d" % (10**6 * x1, 10**6 * x2 - n3, 10**6 * x3 + n2)
    path = folder / "bodies.txt"
    head, tail = path.read_text().split("body %d " % i)
    assert corner in tail
    path.write_text(head + "body %d " % i + tail.replace(corner, "%d %d %d" % (10**6 * x1 + 1, 10**6 * x2 - n3, 10**6 * x3 + n2), 1))


def add(token, amount):
    return lambda t: t[:token] + [str(int(t[token]) + amount)] + t[token + 1:]


CASES = [
    ("untouched data", None, [True, True]),
    ("a patch corner moved by one unit", move_patch_point, [False, False]),
    ("a contact normal reversed", edit("contacts.txt", 0, lambda t: t[:5] + [str(-int(v)) for v in t[5:]]), [False, False]),
    ("a contact point moved", edit("contacts.txt", 7, add(2, 1)), [False, False]),
    ("a separated pair deleted", edit("separations.txt", 3, lambda t: None), [False, False]),
    ("a separating normal reversed", edit("separations.txt", 3, lambda t: t[:2] + [str(-int(v)) for v in t[2:]]), [False, False]),
    ("a class deleted", edit("certificate.txt", 100, lambda t: None), [False, False]),
    ("a class widened", edit("certificate.txt", 0, lambda t: ["*" + t[0][1:]] + t[1:]), [False, False]),
    ("another contact number", edit("certificate.txt", 5, lambda t: t[:7] + [t[6]]), [False, False]),
    ("moving and fixed exchanged in one body", edit("certificate.txt", 9, lambda t: [t[0].translate({77: 70, 70: 77})[:3] + t[0][3:]] + t[1:]), [False, False]),
    # the C program does not read the loosening list
    ("a loosening motion reversed", edit("loosening.txt", 4, lambda t: t[:2] + [str(-int(v)) for v in t[2:]]), [False, True]),
]

bad = 0
for title, change, expected in CASES:
    with tempfile.TemporaryDirectory() as d:
        folder = Path(d)
        for name in FILES:
            shutil.copy(ROOT / "data" / name, folder / name)
        if change:
            change(folder)
        got = verdicts(folder)
    bad += got != expected
    print("%-42s python %-8s C %-8s %s" % (title, *("accepts" if g else "rejects" for g in got), "ok" if got == expected else "UNEXPECTED"))
raise SystemExit("FAILED" if bad else 0)
