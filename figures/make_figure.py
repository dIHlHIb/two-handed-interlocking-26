#!/usr/bin/env python3
"""Draw figures/assembly.png and write figures/assembly.obj from data/. Needs numpy only.

(a) the 26 bodies, coloured by the five twisted tetrahedra of the Snoeyink-Stolfi pattern;
(b) one split: moving bodies in orange, fixed bodies in grey, and its seven blocking contacts."""
import struct
import zlib
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
DATA = HERE.parent / "data"
FAMILY = [1, 0, 2, 3, 1, 2, 3, 4, 4, 0, 2, 3, 4, 3, 2, 3, 4, 4, 0, 4, 3, 0, 1, 1, 0, 1]
COLOURS = np.array([(0, 114, 178), (230, 159, 0), (0, 158, 115), (204, 121, 167), (86, 180, 233)], float)
SPLIT = "MMMMMMMMMMMMMFFFFFFFFFFFFF"     # bodies 0-12 move, 13-25 are fixed
SIZE, OVER, HALF = 900, 2, 4.15          # panel width, oversampling, half width of the view (10^10 units)
VIEW = np.array([0.35, 0.22, 1.0])


def cross(a, b):
    return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])


def sub(a, b):
    return (a[0] - b[0], a[1] - b[1], a[2] - b[2])


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def rows(name):
    return [l.split() for l in (DATA / name).read_text().splitlines() if not l.startswith("#")]


def hull(points):
    """Triangles of the convex hull, outward orientation, exact integers, incremental method."""
    def side(f, p):
        a, b, c = (points[k] for k in f)
        return dot(cross(sub(b, a), sub(c, a)), sub(p, a))
    start = [0, 1]
    start.append(next(k for k in range(2, len(points)) if any(cross(sub(points[1], points[0]), sub(points[k], points[0])))))
    start.append(next(k for k in range(2, len(points)) if side(start, points[k])))
    faces = []
    for skip in range(4):
        f = [v for k, v in enumerate(start) if k != skip]
        faces.append(tuple(f) if side(f, points[start[skip]]) < 0 else (f[0], f[2], f[1]))
    for k, p in enumerate(points):
        visible = [f for f in faces if side(f, p) > 0]
        edges = {(f[a], f[(a + 1) % 3]) for f in visible for a in range(3)}
        faces = [f for f in faces if f not in visible]
        faces += [(a, b, k) for a, b in sorted(edges) if (b, a) not in edges]
    assert all(side(f, p) <= 0 for f in faces for p in points)
    return faces


def load():
    bodies, faces = [], []
    for t in rows("bodies.txt"):
        if t[0] == "body":
            bodies.append([])
        else:
            bodies[-1].append(tuple(map(int, t)))
    for b in bodies:
        faces.append(hull(b))
    return bodies, faces


def frame():
    z = VIEW / np.linalg.norm(VIEW)
    x = np.cross((0, 1, 0), z)
    x /= np.linalg.norm(x)
    return np.array([x, np.cross(z, x), z])


def render(bodies, faces, colours):
    n, r = SIZE * OVER, frame()
    image, depth = np.full((n, n, 3), 255.0), np.full((n, n), -1e9)
    owner = np.full((n, n), -1)
    light = np.array([-0.4, 0.6, 0.7]) / np.linalg.norm([-0.4, 0.6, 0.7])
    for k, (pts, tri) in enumerate(zip(bodies, faces)):
        v = np.array(pts, float) / 1e10 @ r.T
        s = np.column_stack([(v[:, 0] / HALF + 1) * n / 2, (1 - v[:, 1] / HALF) * n / 2])
        for a, b, c in tri:
            m = np.cross(v[b] - v[a], v[c] - v[a])
            if m[2] <= 0:
                continue
            shade = 0.45 + 0.6 * max(0.0, m @ light / np.linalg.norm(m))
            lo = np.maximum(np.floor(s[[a, b, c]].min(0)).astype(int), 0)
            hi = np.minimum(np.ceil(s[[a, b, c]].max(0)).astype(int) + 1, n)
            if (hi <= lo).any():
                continue
            x, y = np.meshgrid(np.arange(lo[0], hi[0]) + 0.5, np.arange(lo[1], hi[1]) + 0.5)
            d = (s[b, 0] - s[a, 0]) * (s[c, 1] - s[a, 1]) - (s[c, 0] - s[a, 0]) * (s[b, 1] - s[a, 1])
            if abs(d) < 1e-12:
                continue
            u = ((x - s[a, 0]) * (s[c, 1] - s[a, 1]) - (s[c, 0] - s[a, 0]) * (y - s[a, 1])) / d
            w = ((s[b, 0] - s[a, 0]) * (y - s[a, 1]) - (x - s[a, 0]) * (s[b, 1] - s[a, 1])) / d
            z = v[a, 2] + u * (v[b, 2] - v[a, 2]) + w * (v[c, 2] - v[a, 2])
            box = (slice(lo[1], hi[1]), slice(lo[0], hi[0]))
            hit = (u >= 0) & (w >= 0) & (u + w <= 1) & (z > depth[box])
            depth[box][hit] = z[hit]
            image[box][hit] = np.minimum(255, colours[k] * shade)
            owner[box][hit] = k
    line = np.zeros((n, n), bool)
    line[1:] |= owner[1:] != owner[:-1]
    line[:, 1:] |= owner[:, 1:] != owner[:, :-1]
    image[line] = 25
    return image


def dots(image, contacts):
    n, r = SIZE * OVER, frame()
    y, x = np.mgrid[0:n, 0:n] + 0.5
    for c in contacts:
        v = r @ (np.array(c[2:5], float) / 1e4)
        q = np.hypot(x - (v[0] / HALF + 1) * n / 2, y - (1 - v[1] / HALF) * n / 2)
        image[q < 11 * OVER] = 255
        image[q < 9 * OVER] = (190, 0, 30)


def png(path, image):
    h, w = image.shape[:2]
    raw = b"".join(b"\0" + image[k].tobytes() for k in range(h))
    chunk = lambda t, d: struct.pack(">I", len(d)) + t + d + struct.pack(">I", zlib.crc32(t + d))
    path.write_bytes(b"\x89PNG\r\n\x1a\n" + chunk(b"IHDR", struct.pack(">IIBBBBB", w, h, 8, 2, 0, 0, 0))
                     + chunk(b"IDAT", zlib.compress(raw, 9)) + chunk(b"IEND", b""))


def main():
    bodies, faces = load()
    print("hull points used", sum(len({v for f in t for v in f}) for t in faces), "triangles", sum(map(len, faces)))
    with open(HERE / "assembly.obj", "w") as f:
        print("# 26 convex bodies, coordinates divided by 10^10. For display only; data/ is exact.", file=f)
        base = 1
        for k, (pts, tri) in enumerate(zip(bodies, faces)):
            print("o body_%02d" % k, file=f)
            for p in pts:
                print("v", *("%.10f" % (c / 1e10) for c in p), file=f)
            for t in tri:
                print("f", *(v + base for v in t), file=f)
            base += len(pts)
    left = render(bodies, faces, COLOURS[FAMILY])
    grey, orange = np.array((185.0, 190, 197)), np.array((236.0, 137, 40))
    right = render(bodies, faces, [orange if s == "M" else grey for s in SPLIT])
    fits = [t for t in rows("certificate.txt") if all(a in ("*", b) for a, b in zip(t[0], SPLIT))]
    flip = SPLIT.translate({77: 70, 70: 77})
    fits += [t for t in rows("certificate.txt") if all(a in ("*", b) for a, b in zip(t[0], flip))]
    assert len(fits) == 1
    contacts = [list(map(int, t)) for t in rows("contacts.txt")]
    print("blocking contacts of the split", [contacts[int(k)][:2] for k in fits[0][1:]])
    dots(right, [contacts[int(k)] for k in fits[0][1:]])
    gap = np.full((left.shape[0], 40 * OVER, 3), 255.0)
    both = np.hstack([left, gap, right])
    h, w = both.shape[:2]
    both = both.reshape(h // OVER, OVER, w // OVER, OVER, 3).mean((1, 3))
    png(HERE / "assembly.png", both.round().astype(np.uint8))


if __name__ == "__main__":
    main()
