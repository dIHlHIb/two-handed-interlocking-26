#!/usr/bin/env python3
"""Exact check of the 26-body assembly. Standard library only, integers and fractions only.

usage: python3 check.py [data directory]

1. geometry: the 26 hulls have disjoint interiors and the listed contacts are real;
2. blocking: every line of the certificate passes the seven-contact test;
3. covering: the lines are pairwise disjoint and together contain every split once;
4. loosening: after removal of any one body, some other body can start to move.
"""
import sys
from fractions import Fraction
from itertools import combinations
from pathlib import Path

N = 26
SCALE = 10**6


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def cross(a, b):
    return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])


def need(condition, message):
    if not condition:
        raise SystemExit("REJECTED: " + message)


def lines(path):
    for line in path.read_text().splitlines():
        if line and not line.startswith("#"):
            yield line.split()


def read_bodies(path):
    bodies, left = [], 0
    for t in lines(path):
        if t[0] == "body":
            need(left == 0 and int(t[1]) == len(bodies), "body header")
            left = int(t[2])
            bodies.append([])
        else:
            need(left > 0 and len(t) == 3, "point line")
            bodies[-1].append(tuple(map(int, t)))
            left -= 1
    need(left == 0 and len(bodies) == N, "number of bodies")
    return bodies


def patch(x, n):
    """The six points SCALE*x +- e x n, e running through the unit vectors."""
    for e in ((1, 0, 0), (0, 1, 0), (0, 0, 1)):
        c = cross(e, n)
        for s in (1, -1):
            yield tuple(SCALE * a + s * b for a, b in zip(x, c))


def check_geometry(bodies, contacts, separations, extra):
    seen = set()
    built = [set() for _ in range(N)]
    for k, *r in extra:
        built[k].update(patch(r[:3], r[3:]))
    for i, j, *r in contacts:
        x, n = tuple(r[:3]), tuple(r[3:])
        need(0 <= i < j < N and (i, j) not in seen and any(n), "contact record")
        seen.add((i, j))
        for p in patch(x, n):
            built[i].add(p)
            built[j].add(p)
            need(p in bodies[i] and p in bodies[j], "patch point missing")
        a = [dot(p, n) for p in bodies[i]]
        b = [dot(p, n) for p in bodies[j]]
        need(min(a) < max(a) == SCALE * dot(x, n) == min(b) < max(b), "contact plane")
    for i, j, *n in separations:
        need(0 <= i < j < N and (i, j) not in seen, "separation record")
        seen.add((i, j))
        need(max(dot(p, n) for p in bodies[i]) < min(dot(p, n) for p in bodies[j]), "strict separation")
    need(len(seen) == N * (N - 1) // 2, "some pair is not treated")
    need(built == [set(b) for b in bodies], "bodies.txt differs from the patches")


def left_null_vector(rows):
    """Vector h with h[6] = 1 and sum h[r]*rows[r] = 0; None if the first six rows are dependent."""
    a = [[Fraction(rows[c][r]) for c in range(7)] for r in range(6)]
    for c in range(6):
        k = next((k for k in range(c, 6) if a[k][c]), None)
        if k is None:
            return None
        a[c], a[k] = a[k], a[c]
        q = a[c][c]
        a[c] = [v / q for v in a[c]]
        for k in range(6):
            if k != c and a[k][c]:
                q = a[k][c]
                a[k] = [u - q * v for u, v in zip(a[k], a[c])]
    return [-a[r][6] for r in range(6)] + [Fraction(1)]


def check_certificate(contacts, certificate):
    classes, total = [], 0
    for pattern, *ids in certificate:
        need(len(pattern) == N and set(pattern) <= set("MF*") and len(ids) == 7, "certificate line")
        moving = sum(1 << b for b in range(N) if pattern[b] == "M")
        fixed = sum(1 << b for b in range(N) if pattern[b] == "F")
        need(moving and fixed, "trivial split")
        rows = []
        for k in map(int, ids):
            need(0 <= k < len(contacts), "contact number")
            i, j, *r = contacts[k]
            need({pattern[i], pattern[j]} == {"M", "F"}, "contact does not cross the split")
            s = 1 if pattern[i] == "M" else -1
            rows.append([s * v for v in (*r[3:], *cross(r[:3], r[3:]))])
        h = left_null_vector(rows)
        need(h is not None and min(h) > 0, "seven-contact test")
        need(all(sum(a * row[c] for a, row in zip(h, rows)) == 0 for c in range(6)), "null vector")
        classes.append((moving, fixed))
        total += 1 << pattern.count("*")
    for (m, f), (p, q) in combinations(classes, 2):
        # A split and its complement are the same split, so both comparisons are needed.
        need((m & q) | (f & p), "two classes overlap")
        need((m & p) | (f & q), "two classes overlap after exchanging the groups")
    need(total == 2 ** (N - 1) - 1, "classes do not add up to all splits")
    return len(classes), total


def check_loosening(bodies, contacts, records):
    removed = set()
    for d, k, *r in records:
        v, w = r[:3], r[3:]
        need(0 <= k < N and d != k, "loosening record")
        removed.add(d)
        for i, j, *c in contacts:
            if k in (i, j) and d not in (i, j):
                x, n = c[:3], c[3:]
                s = 1 if i == k else -1
                for p in bodies[k]:
                    if dot(p, n) == SCALE * dot(x, n):
                        need(s * (dot(n, v) + dot(cross(p, n), w)) < 0, "loosening motion")
    need(removed == set(range(N)), "loosening list incomplete")


def main():
    data = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parent.parent / "data"
    bodies = read_bodies(data / "bodies.txt")
    contacts = [tuple(map(int, t)) for t in lines(data / "contacts.txt")]
    separations = [tuple(map(int, t)) for t in lines(data / "separations.txt")]
    extra = [tuple(map(int, t)) for t in lines(data / "extra_patches.txt")]
    check_geometry(bodies, contacts, separations, extra)
    print("geometry ok: %d bodies, %d contacts, %d strictly separated pairs" % (N, len(contacts), len(separations)))
    classes, total = check_certificate(contacts, list(lines(data / "certificate.txt")))
    print("certificate ok: %d classes, %d splits, each blocked and covered once" % (classes, total))
    check_loosening(bodies, contacts, [tuple(map(int, t)) for t in lines(data / "loosening.txt")])
    print("loosening ok: after removal of any one body another body can start to move")
    print("ACCEPTED")


if __name__ == "__main__":
    main()
