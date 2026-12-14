# What Lean checks in Diffraction twins

This guide follows the [paper](output/pdf/diffraction-twins.pdf). The paper and its [first release](https://github.com/academiccomeback/diffraction-twins/releases/tag/v1.0.0) are preserved. Page 18 describes the proof files available at that release. The source on this branch extends that work.

The nine numbered theorems have Lean statements and proofs. Two other numbered items are computational results. Their scope is listed separately below. These distinctions matter for interpreting both the paper and a successful replay.

## Where to read each statement

All names below start with `Diffraction.`. Follow the links to inspect the hypotheses, especially the definitions of a signal, an edit, a crossing and a continuum field.

| Paper | Entry point | What is proved |
| --- | --- | --- |
| Theorem 2, p. 4 | [Recovery.theorem2](lean/Diffraction/Recovery/Toggle.lean) | Equal clean and one-toggle powers at every frequency force translation or translated central inversion. [Crossing](lean/Diffraction/Recovery/Crossing.lean) relates this to the electrical test in a common box. |
| Theorem 3, p. 5 | [Family.theorem3](lean/Diffraction/Family/Construction.lean) | For all positive r and s the explicit binary masks fit, match contacts, have equal powers and attain the stated two distances with face or diagonal steps. [Area](lean/Diffraction/Family/Area.lean) proves the universal lower bounds. |
| Theorem 4, p. 6 | [Family.theorem4](lean/Diffraction/Family/Detector.lean) | For odd r the quarter-turn reading separates the two one-toggle classes by at least 4s + 2. The file also proves a strict half-margin decoding rule. |
| Theorem 5, pp. 7–8 | [Family.theorem5](lean/Diffraction/Family/Width.lean) | The minimum three-row width exists and lies between the radical lower bound and 7g + 5 for every positive g. The equality for all g remains a separate conjecture. |
| Theorem 6, pp. 9–10 | [Continuum.theorem6](lean/Diffraction/Recovery/ContinuumFamily.lean) | For every positive r and s and 0 < ε ≤ 1 the continuous conductance ratio is bounded below by s / (3(7s + 5)ε) and above by 1 / ε. |
| Theorem 7, p. 12 | [Routing.theorem7](lean/Diffraction/Routing/Theorem7.lean) | The tile replacement preserves displacement counts and contacts and gives the deletion, diagonal addition and fixed-slice bounds for positive scale in up to three dimensions. |
| Theorem 8, p. 13 | [Recovery.theorem8](lean/Diffraction/Recovery/Reference.lean) | A common nonzero real centrosymmetric reference reduces the ambiguity to the original mask and its central inversion. Includes the two-reference and complement statements. |
| Theorem 9, p. 14 | [Recovery.theorem9](lean/Diffraction/Recovery/Parity.lean) | Two exact powers at the given angle recover the whole known rectangle. This includes the integer identity, bit decoder and reconstruction of the mask. |
| Theorem 11, pp. 21–24 | [General.theorem11](lean/Diffraction/General/Theorem11.lean) | Every positive edit budget has a design of the stated area. The conclusion includes both electrical guarantees, all-frequency clean equality, strict grid separation and the decoder for bounded RMS errors. |

### How to inspect Theorem 11

Start with `Design` in [Theorem11.lean](lean/Diffraction/General/Theorem11.lean). An observation is a real array on the full (2w − 1) by (2h − 1) grid. A label includes the source and the actual set of changed cells. Two distinct pristine labels have the same report. All other distinct labels, including two edits of the same source, are separated by more than √2 k. The theorem assumes only that k is a positive natural number.

1. [Horizontal](lean/Diffraction/General/Horizontal.lean) and [vertical](lean/Diffraction/General/Vertical.lean) existence give the two words. [Specialization](lean/Diffraction/General/HorizontalSpecialization.lean), [sparse encoding](lean/Diffraction/General/Count.lean) and [the half-word argument](lean/Diffraction/General/CountHalf.lean) discharge the key counting steps.
2. [Masks](lean/Diffraction/General/Masks.lean) and [edits](lean/Diffraction/General/Edits.lean) connect the words to actual binary masks, surviving paths and empty columns.
3. [Response](lean/Diffraction/General/Response.lean), [mixed columns](lean/Diffraction/General/Mixed.lean) and [separation](lean/Diffraction/General/Separation.lean) control cancellation, including the quadratic edit terms.
4. [Grid Parseval](lean/Diffraction/General/FourierGrid.lean) identifies the squared RMS difference with the integer energy of the histogram difference. [Decoding](lean/Diffraction/General/Fourier.lean) gives a finite nearest-candidate rule. It uses exact real comparisons and has no runtime guarantee.
5. [Sampling](lean/Diffraction/General/Sampling.lean) bounds the fraction of failing word pairs by 4 / 2^(187k) + 4 / 2^(92k). [Optimality](lean/Diffraction/General/Optimality.lean) proves the area obstruction and the single-edit upper bound. In fact the squared RMS distance for a single valid toggle is at most four times the population plus one.

### What the analysis assumes

[Continuum.lean](lean/Diffraction/Recovery/Continuum.lean) defines the admissible class using absolute continuity along almost every horizontal and vertical line, square integrability, matching interface values and fixed left and right potentials. The energies are Lebesgue integrals. The infimum ranges over this whole class. The proof uses the linewise formulation directly. It does not separately formalize its equivalence to a distributional definition of the Sobolev space. The numerical enclosure in the paper requires extra trial-field checks.

## Computational claims and boundaries

| Claim | What the reader can check | Remaining evidence |
| --- | --- | --- |
| Result 1, pp. 2–3 and 15–18 | [Concrete](lean/Diffraction/Concrete.lean) checks explicit witnesses by kernel arithmetic. [Figure 6](lean/Diffraction/Routing/Figure6.lean) includes exact distances for the 70-site pair. | A witness establishes attainability. The exclusions of smaller boxes and the atlas classification still rely on the enumerations. |
| Three-row equality through g = 11 | Theorem 5 supplies both general bounds. | The separate finite equality test uses the three-row search. |
| Continuum enclosure and mesh values | The general inequality and its 26 × 9 specialization are in Lean. | The sharper interval uses the archived rational trial fields and [certify.py](src/certify.py). |
| Result 10, pp. 19–20 | [Return](lean/Diffraction/Return.lean) checks a four-change return and the squared-distance-eight witness. The grid identity, nearest rule and midpoint bound hold generally. | Counting every coincidence and excluding smaller positive distances require the finite comparisons. |
| Atlas return radii, p. 25 | [Review guide](REVIEW.md) and the public scripts and records. | The full atlas statistics and constrained searches remain computational evidence. |

## Repeat the checks

With the [pinned toolchain](lean/lean-toolchain) on PATH, run these commands from the repository root.

```text
python -B release.py verify
python -B reproduce.py cache
python -B reproduce.py lean
```

The last command builds [Diffraction](lean/Diffraction.lean), runs the original [85 dependency queries](lean/Audit.lean), regenerates and compares the [current dependency index](results/lean/index.txt), then runs `leanchecker` per module and on the entire import graph with `--fresh`. The latter starts from an empty environment and includes imported dependencies. This takes substantially longer than an incremental build.

[ProofAudit.lean](lean/ProofAudit.lean) traverses the imported project modules. It rejects project axioms and checks the transitive dependencies of theorems, including private helpers, against `propext`, `Classical.choice` and `Quot.sound`. The index lists public theorem entries, including supporting lemmas. [The comparison script](tests/lean_index.py) also checks that the module list covers the source tree. An entry count is not a count of paper results. The shorter `python -B reproduce.py check` checks the archived records without invoking Lean.

[Build log](results/lean/build-current.txt) · [Module replay](results/lean/modules-current.txt) · [Fresh replay](results/lean/fresh-current.txt) · [Research review guide](REVIEW.md)

Kernel checking establishes the formal statements under their stated definitions. Independent review of the modeling choices, translation from the paper, computational searches and novelty remains valuable.
