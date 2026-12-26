# What the Lean proof covers

The main theorem is proved in Lean in coordinates: Theorem 1(a), Theorem 1(b) and immobility under continuous motions, for every proper division, over any ordered number system with the laws of `Lock.Line`. The step from these coordinates to ordinary Euclidean space is not proved in Lean. No real numbers are constructed, and the standard equivalences for convex hulls, rigid motions and continuity remain outside.

Run `sh check.sh` with Lean 4.19.0 and Std. The checker rebuilds in a fresh directory and audits the main results and their dependencies. No native_decide, external solver or C compilation is used.

| Claim | Scope | Lean declarations |
|---|---|---|
| Section II, 60 generators per body and shared patches | PROVED | `Lock.generators`, `Lock.shared`, `Lock.contact_planes` |
| Lemma 1, plane data for all 325 pairs | PROVED | `Lock.separation`, `Lock.strict_planes`, `Lock.sizes` |
| Lemma 1, nonempty and disjoint interiors in support coordinates | PROVED | `Lock.solid`, `Lock.disjoint`, `Lock.inside_hull`. The interior witness has denominator two. |
| Lemma 2, local inequality from disjoint open interiors | PROVED | `Lock.frames`, `Lock.reconstruct`, `Lock.pyramid`, `Lock.perturb_pyramid`, `Lock.no_crossing`, `Lock.contact_test` |
| Consequence of Lemmas 3–4 and Theorem 1(a), every proper split | PROVED | `Lock.blocks_sound`, `Lock.sound`, `Lock.complete`, `Lock.all_sides`, `Lock.rigidity` |
| Lemma 4, coverage, uniqueness in the text file and signs of cofactors | PROVED in part | `Lock.complete` proves sufficient coverage by row elimination. No parser, uniqueness or determinant comparison. |
| Theorem 1(b), isolation for unit-quaternion poses in support coordinates | PROVED | `Lock.screw_row`, `Lock.exact_cone`, `Lock.home_near`, `Lock.open_near`, `Lock.isolation`, `Lock.assembly` |
| No continuous motion relative to the fixed group in these coordinates | PROVED | `Lock.open_away`, `Lock.immobile`, `Lock.two_hands` fix every point, for arbitrary connected time with the continuity laws below. |
| Specialization to a constructed real Euclidean space | NOT covered | No real type, real topology, compactness, equivalence of support tests to convex combinations over the reals, or proof of the quaternion parametrization theorem. |
| Deletion proposition | PROVED in part | `Lock.removal` proves the strict velocity tests. The existence of small motions after deletion remains in the paper. |

## Meaning of the coordinate theorem

`Lock.Line` gives ordered arithmetic with integer constants. Every comparison is exact. `Lock.intLine` is checked. For the usual real reading take the ordered real field. A homogeneous point `(p,d)` means p/d with d positive. `Hull` and `Inside` use all nonzero linear functionals. In each direction some generator must project at least as far as the point, strictly farther for the interior. `Free` tests every ordered pair across the split and every interior point of the first against the open interior of the second. Boundary contact is allowed. `Allowed` is a stronger auxiliary check used at the identity. The main result assumes only `Free`.

`Pose` stores a quaternion (w,q) and a translation. `UnitPose` requires squared norm one. `act` uses the standard rotation formula, with the conjugate rotation and rotated negative translation for the inverse. `Home` permits either quaternion sign. `Near` is an explicit finite open neighborhood of both representatives of the identity. It requires w nonzero and the lateral tests at each contact in both directions. It places no restriction on the sign of the normal displacement.

For each side the checker reconstructs four patch points P ± u, P ± v and one apex P + d. It verifies an integer right inverse up to a positive determinant. The four lateral tests say the four base weights are positive. Crossing makes the apex weight positive as well. `perturb` and `blend_inside` then put an interior point of the first body inside the second. Subtracting inverse from forward displacement cancels the symmetric rotation terms exactly. The existing cone proof forces the resulting six coordinates to vanish. Since w is nonzero this forces q and the translation to vanish.

`Time` records finite open-set operations, connectedness and the arithmetic closure of continuous scalar functions. `Continuous` tests squared quaternion entries, translation and forward and inverse displacements of integer points. These are continuous for the usual real rigid motions and independent of quaternion sign. No differentiability is required. `motion_example` supplies all hypotheses with integer arithmetic, the figure split, two connected time points with indiscrete topology and the identity pose. `start_ok` works for every allowed scalar system and split.

## Finite certificates

`Tables.lean` transcribes the contact, extra patch, separation and loosening data. The hull generators are recomputed from the two patch tables. The theorem does not read the redundant point list. All arithmetic is exact and unbounded. Each split is a Boolean function on indices 0 through 25. Values at other indices are ignored. In `Lock.row`, the three angular coordinates multiply the torque at x, so the velocity list is (v, 10⁶ω). `Lock.Scalars` lists the elementary identities and order laws used in the proof. It can be instantiated with an ordered additive group with integer scaling. Lean checks the integer instance and the Figure 1 split at zero velocity in `Lock.example_split`. No real-number library is assumed.

The six split files fix body 3 on the moving side and use a total of 1,419 seven-contact leaves. In each decimal choice number, read successive base-64 digits from the least significant end. The low and high three bits index two rows. The first pivot is positive, the other nonpositive, and the first pair at each level has strictly opposite signs. A positive multiple of one row and a nonnegative multiple of the other cancel the leading coordinate. Recurse on the remaining coordinates. When these are zero the first pair forces the leading coordinate to vanish too. The kernel verifies every choice. None of the choices needs to be trusted.

The three statement mutations extend the split witness range to 27 bodies, reduce the generator count to 59 and double the asserted image point. Code follows MIT. Text and data follow CC BY 4.0, dIHlHIb, 2026.
