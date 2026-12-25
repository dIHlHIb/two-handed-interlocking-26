# What the Lean proof covers

The main theorem is proved in Lean only in part. Theorem 1(a), no nonzero infinitesimal motion for any division, is proved in coordinates from the contact inequalities. Theorem 1(b), isolation and hence immobility under continuous motions, is not proved in Lean.

Run `sh check.sh` with Lean 4.19.0 and Std. Each check uses a fresh directory. No external solver, native proof evaluation or C compilation is required.

| Claim in the paper | Scope | Lean declaration |
|---|---|---|
| Section II, 60 points per body, a shared patch on each contact | PROVED | `Lock.generators`, `Lock.shared`, `Lock.contact_planes` |
| Lemma 1, point inequalities for every pair, including a strict separator for each listed noncontact | PROVED | `Lock.separation`, `Lock.strict_planes`, `Lock.contact_planes`, `Lock.sizes` |
| Lemma 1, extension to solid convex hulls and nonempty interiors | NOT covered | `Lock.body` describes the generators only |
| Lemma 2, neighborhood of an actual contact | NOT covered | No topology of rigid motions |
| Lemma 3 and Theorem 1(a), zero is the only six-coordinate motion satisfying all the oriented contact inequalities | PROVED | `Lock.blocks_sound`, `Lock.rigidity` |
| Lemma 4, all proper divisions are blocked | PROVED | `Lock.sound`, `Lock.complete`, `Lock.all_sides` |
| Lemma 4 as a statement about the particular text file, uniqueness and the cofactor signs | PROVED in part | `Lock.complete` uses the seven indices per case in a decision tree and a different elimination test. No file parser or equivalence theorem for determinants. |
| Theorem 1(b), isolation and continuous immobility | NOT covered | No passage from finite positions to an infinitesimal motion |
| Proposition on deleting one body | PROVED in part | `Lock.removal` proves strict inward velocities at every relevant generating point. No small-time existence proof. |

## Reading the certificate

`Tables.lean` transcribes the contact, extra patch, separation and loosening data. The hull generators are recomputed from the two patch tables. The theorem does not read the redundant point list. All arithmetic is exact and unbounded. Each split is a Boolean function on indices 0 through 25. Values at other indices are ignored. In `Lock.row`, the three angular coordinates multiply the torque at x, so the velocity list is (v, 10⁶ω). `Lock.Scalars` lists the elementary identities and order laws used in the proof. It can be instantiated with an ordered additive group with integer scaling. Lean checks the integer instance and the Figure 1 split at zero velocity in `Lock.example_split`. No real-number library is assumed.

The six split files fix body 3 on the moving side and use a total of 1,419 seven-contact leaves. In each decimal choice number, read successive base-64 digits from the least significant end. The low and high three bits index two rows. The first pivot is positive, the other nonpositive, and the first pair at each level has strictly opposite signs. A positive multiple of one row and a nonnegative multiple of the other cancel the leading coordinate. Recurse on the remaining coordinates. When these are zero the first pair forces the leading coordinate to vanish too. The kernel verifies every choice. None of the choices needs to be trusted.

The three negative tests request a seventh velocity coordinate, a 27th body and 59 instead of 60 generators. The code follows the package MIT licence. The text and transcribed or rearranged data follow CC BY 4.0, dIHlHIb, 2026.
