# 26 convex bodies that cannot be taken apart with two hands

![The assembly, and one blocked division](figures/assembly.png)

**Result.** There are 26 convex polyhedra in space, with disjoint interiors and integer vertices, such that for *every*
division into two groups neither group can be moved as a rigid body relative to the other, not even slightly, by any
combination of translations and rotations. In particular the 26 bodies cannot be taken apart with two hands.

**Background.** J. Snoeyink and J. Stolfi ([1994](https://doi.org/10.1007/BF02574386)) gave such an example with 30 bodies.
M. Abrahamsen and D. Halperin ([Ten Problems in Geobotics](https://doi.org/10.57717/cgt.v5i1.85), Section 5;
[arXiv version](https://arxiv.org/abs/2408.12657), p. 15) asked whether fewer than 30 convex objects suffice.
The example here answers this with yes. The definition is the one of Snoeyink and Stolfi: convex bodies with disjoint
interiors that may touch, arbitrary continuous rigid motions, no relative motion inside either group.

The proof is in [paper/paper.pdf](paper/paper.pdf) (6 pages). It rests on a list of 1419 cases that together cover all
2^25 - 1 = 33,554,431 divisions. Each case is settled by seven contacts and the signs of seven integer determinants.

## Lean verification

The main theorem is proved in Lean 4 in coordinates. This covers Theorem 1(a), Theorem 1(b) and the conclusion that no
continuous two-hand motion moves either group, for every one of the 2^25 - 1 divisions. The numbers may come from any
ordered system with the laws listed in [STATUS.md](STATUS.md). The step from these coordinates to ordinary Euclidean
space is not proved in Lean. It consists of standard facts: the real numbers satisfy the listed laws, support
inequalities describe convex hulls and their interiors, unit quaternions with translations give all rigid motions, and
continuous motions satisfy the listed continuity laws.

`Lock.assembly` is the final theorem. It starts from the integer tables and forbids only overlap of open interiors, so
touching is allowed. Lean also checks the 60 generating points per body, a separating plane for each of the 325 pairs,
nonempty and disjoint interiors, and the strict velocity inequalities after each deletion. That a motion then exists
after a deletion is proved only in the paper.

Run `sh check.sh` with Lean 4.19.0 and Std. See [STATUS.md](STATUS.md) for the exact model and the different elimination
certificate.

## Check it

    sh run.sh

This needs Python 3.8 or later (standard library only) and a C compiler with 128-bit integers (gcc or clang).
It takes a few seconds of computing time and does the following:

1. `verify/check.py`, exact fractions: the bodies have disjoint interiors, the 113 contacts are real, every case passes the
   seven-contact test, and the cases cover every division once. It also checks that after removal of any one body some
   other body can start to move.
2. `verify/check.c`, 128-bit integers and other formulas: the same geometry and cases; all 33,554,431 divisions are
   visited one by one.
3. `tests/test_tamper.py`: damaged data are rejected, nine changes of the geometry or certificate by both checkers and a
   reversed loosening motion by the Python checker (the C program does not read that list).
4. `verify/six_tetrahedra.py`: a comparison with a recent preprint, see below.

## Data (plain text, integers)

| File | Content |
|---|---|
| `data/bodies.txt` | the 26 bodies; each is the convex hull of its 60 listed points |
| `data/contacts.txt` | the 113 contacts: bodies, contact point, normal |
| `data/extra_patches.txt` | 34 patches without partner, needed only to define the bodies |
| `data/separations.txt` | a strictly separating direction for each of the other 212 pairs |
| `data/certificate.txt` | the 1419 cases: M (moves), F (fixed), * (either) for each body, then seven contact numbers |
| `data/loosening.txt` | for each removed body, a body that can then move, and its velocity |
| `figures/assembly.obj` | a rounded 3D model for display only |

`python3 figures/make_figure.py` (needs numpy) redraws the picture and the model. `python3 paper/make_table.py` rewrites
the table in the paper. The paper compiles with any LaTeX installation that has the class IEEEtran.

## Related work

J. W. G. Seamons ([Zenodo, 17 December 2026](https://doi.org/10.5281/zenodo.25314088)) showed that six tetrahedra can hold
each other so that no *single* body can move while the other five are fixed. That is a different question: the preprint
says so, and two hands can take those six tetrahedra apart by one translation (`verify/six_tetrahedra.py`).

## Limits

- 26 is not claimed to be the smallest number. The only lower bound known to us is 6.
- The contact patches are more than a million times smaller, in diameter, than the bodies are long. This is a mathematical object; a printed
  copy with ordinary tolerances would not reproduce the contacts.
- A search on 24 December 2026 found no earlier example with fewer than 30 bodies. Such a search can miss work.
- The construction, the proofs, the programs and the text were produced with heavy use of AI systems. A separate AI review
  re-derived the proof and re-checked the data with its own program. No human expert and no journal has reviewed this work.

## License

Programs: MIT ([LICENSE](LICENSE)). Text, figure and data: CC BY 4.0 ([LICENSE-CC-BY-4.0.md](LICENSE-CC-BY-4.0.md)).
To cite, see [CITATION.cff](CITATION.cff).
