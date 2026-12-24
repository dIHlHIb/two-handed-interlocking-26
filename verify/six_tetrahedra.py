#!/usr/bin/env python3
"""Two hands take the six tetrahedra of Seamons (doi:10.5281/zenodo.25314088) apart.

The rows "i j a b c h" are the nine rows of Table 1 of that preprint (J. W. G. Seamons, CC BY 4.0)
that separate {0,1,2} from {3,4,5}: body i lies in ax+by+cz <= h and body j in the opposite half-space.
If ax+by+cz is negative for the direction t, body i moves away from body j along t."""
ROWS = """0 3 -2 -5 6 1
0 4 -41 -163 257 19
0 5 -74 -257 215 15
1 3 -59 -349 -13 -28
1 4 -1 -5 3 0
1 5 -33 -179 -179 -22
2 3 -87 -193 318 56
2 4 12 -23 -338 -44
2 5 0 -4 -17 -2"""
t = (10, 10, 1)
speeds = [sum(a * b for a, b in zip(map(int, r.split()[2:5]), t)) for r in ROWS.splitlines()]
print("normal speeds of {0,1,2} along", t, ":", speeds)
if len(speeds) != 9 or max(speeds) >= 0:
    raise SystemExit("REJECTED")
print("the group {0,1,2} translates to infinity")
