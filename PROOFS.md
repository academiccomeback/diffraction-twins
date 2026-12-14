# What Lean checks in Diffraction twins

This guide follows the [paper](output/pdf/diffraction-twins.pdf). The paper and its [first release](https://github.com/academiccomeback/diffraction-twins/releases/tag/v1.0.0) are preserved. Page 18 describes the proof files available at that release. The source on this branch extends that work.

The nine numbered theorems and the finite classification in Result 10 have Lean statements and proofs. The remaining computational claims have different levels of coverage. The tables below distinguish what follows from each proof.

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
| Result 10, p. 19 | [Returns.result10](lean/Diffraction/Returns/Result10.lean) | All labels through three edits are identified apart from the two clean labels. Exactly twelve positive returns occur through four edits, all four against four. Two preserve contacts and the electrical distinction. |
| Theorem 11, pp. 21–24 | [General.theorem11](lean/Diffraction/General/Theorem11.lean) | Every positive edit budget has a design of the stated area. The conclusion includes both electrical guarantees, all-frequency clean equality, strict grid separation and the decoder for bounded RMS errors. |

### Why the count in Result 10 is conclusive

A label consists of a source and a set of distinct sites. [Sites](lean/Diffraction/Returns/Sites.lean) connects the site numbers to actual coordinates, with site x + 6y at (x, y). [Returns.identify_coordinates](lean/Diffraction/Returns/Result10.lean) accepts arbitrary edit sets in that box. The three-edit class has 52,580 labels and 52,579 distinct spectra.

1. [Histogram](lean/Diffraction/Returns/Histogram.lean) proves that equality of full Fourier powers is equivalent to equality of a pair-count product in radix 64. Each digit counts at most 54 pairs, so no carry can move between digits.
2. [Projection](lean/Diffraction/Returns/Projection.lean) takes a residue of this product. Different residues prove different spectra. To establish a match, [Twins](lean/Diffraction/Returns/Twins.lean) checks the complete products for the clean pair and the twelve edited pairs.
3. The [certificate generator](src/return_certificate.py) proposes examples for 685,069 distinct residues. [Count](lean/Diffraction/Returns/Count.lean) proves the interval and ordering checks sound. [Labels](lean/Diffraction/Returns/Labels.lean) proves that every example comes from a legal label among the 685,082 through four edits. The generator may choose the order but cannot certify it.
4. [Classification](lean/Diffraction/Returns/Classification.lean) removes one label from each known pair. The remaining set has exactly the lower-bound size, so any further coincidence is impossible. [Crossings](lean/Diffraction/Returns/Crossings.lean) checks the electrical conditions on the returns.

### How to inspect Theorem 11

Start with `Design` in [Theorem11.lean](lean/Diffraction/General/Theorem11.lean). An observation is a real array on the full (2w − 1) by (2h − 1) grid. A label includes the source and the actual set of changed cells. Two distinct pristine labels have the same report. All other distinct labels, including two edits of the same source, are separated by more than √2 k. The theorem assumes only that k is a positive natural number.

1. [Horizontal](lean/Diffraction/General/Horizontal.lean) and [vertical](lean/Diffraction/General/Vertical.lean) existence give the two words. [Specialization](lean/Diffraction/General/HorizontalSpecialization.lean), [sparse encoding](lean/Diffraction/General/Count.lean) and [the half-word argument](lean/Diffraction/General/CountHalf.lean) discharge the key counting steps.
2. [Masks](lean/Diffraction/General/Masks.lean) and [edits](lean/Diffraction/General/Edits.lean) connect the words to actual binary masks, surviving paths and empty columns.
3. [Response](lean/Diffraction/General/Response.lean), [mixed columns](lean/Diffraction/General/Mixed.lean) and [separation](lean/Diffraction/General/Separation.lean) control cancellation, including the quadratic edit terms.
4. [Grid Parseval](lean/Diffraction/General/FourierGrid.lean) identifies the squared RMS difference with the integer energy of the histogram difference. [Integral Parseval](lean/Diffraction/General/FourierIntegral.lean) gives the same value over the full frequency torus. [Decoding](lean/Diffraction/General/Fourier.lean) gives a finite nearest-candidate rule. It uses exact real comparisons and has no runtime guarantee.
5. [Sampling](lean/Diffraction/General/Sampling.lean) bounds the fraction of failing word pairs by 4 / 2^(187k) + 4 / 2^(92k). [Optimality](lean/Diffraction/General/Optimality.lean) proves the area obstruction and the single-edit upper bound. In fact the squared RMS distance for a single valid toggle is at most four times the population plus one.

### What the analysis assumes

[Continuum.lean](lean/Diffraction/Recovery/Continuum.lean) defines the admissible class using absolute continuity along almost every horizontal and vertical line, square integrability, matching interface values and fixed left and right potentials. The energies are Lebesgue integrals. The infimum ranges over this whole class. The proof uses the linewise formulation directly. It does not separately formalize its equivalence to a distributional definition of the Sobolev space. The numerical enclosures also use the verified trial fields described below.

### What establishes the separation margins

On the 6 × 9 box the exact squared RMS distances are as follows. The comparisons are between distinct labels and omit the pair of pristine readings.

| Allowed edits per label | Both A | Both B | Across sources | Strict RMS error limit |
| --- | ---: | ---: | ---: | ---: |
| At most one | 28 | 24 | 16 | 2 |
| At most two | 20 | 20 | 8 | √2 |
| At most three | 20 | 20 | 8 | √2 |

[Margin.table](lean/Diffraction/Margin/Table.lean) proves both a universal lower bound and an attaining pair in every cell. [Metric](lean/Diffraction/Margin/Metric.lean) ties the integer costs to the optical grid. The proof uses symmetry between opposite lags. If two readings differ in enough low bits of their counts, those lags alone give the required distance. [Bounds](lean/Diffraction/Margin/Bounds.lean) forces any remaining pair into a shared group in at least one projection. [Survey](lean/Diffraction/Margin/Survey.lean) checks that the groups cover the full class and that every comparison within a group meets the bound. [The generator](src/margin_certificate.py) proposes the groupings.

[Margin.sharp_thresholds](lean/Diffraction/Margin/Decision.lean) proves recovery below each limit and constructs a midpoint observation with incompatible correct answers at the limit itself. [Returns.Spectra](lean/Diffraction/Returns/Spectra.lean) counts the actual intensity functions. At radius three there are 52,579, and at radius four there are 685,069.

For the 26 × 9 example on page 24, [Double.identify and Double.spectra](lean/Diffraction/Double/Theorem.lean) prove that the 54,992 labels through two edits give 54,991 distinct spectra. The only shared spectrum comes from the two clean masks. This calculation has its own [proposed witnesses](src/double_certificate.py) and [proof of coverage](lean/Diffraction/Double/Count.lean).

### Numerical enclosures in the continuum model

[CertifiedFields](lean/Diffraction/Recovery/CertifiedFields.lean) proves all eight ratio intervals on page 10. For each of the four geometries and each of two conductivity contrasts, the calculation checks primal and dual trial fields for each mask. The [generator](src/fem_certificates.py) reads the archived data. Lean computes the 32 rational energies, checks admissibility and returns to the original domains. In particular the bound [52,657.716, 52,771.199] for the 26 × 9 pair at contrast one million holds in the stated continuum model without mesh extrapolation.

## Computational claims and boundaries

| Claim | What the reader can check | Remaining evidence |
| --- | --- | --- |
| Result 1, pp. 2–3 and 15–18 | [Concrete](lean/Diffraction/Concrete.lean) checks explicit witnesses. [Sharpness](lean/Diffraction/Routing/Sharp.lean) proves the scaled bounds are attained in Figure 6. [Enumeration.covered](lean/Diffraction/Enumeration/Finite.lean) reduces the problem to a finite search using [integer factorization](lean/Diffraction/Enumeration/Factors.lean) and [parity reduction](lean/Diffraction/Enumeration/Parity.lean). [Coverage](lean/Diffraction/Enumeration/Coverage.lean) and the [manifest](lean/Diffraction/Enumeration/Manifest.lean) give the shape restrictions and job counts of 712, 646 and 512. | Excluding every smaller box and classifying the full atlas require evaluating those cases. |
| Three-row equality through g = 11 | Theorem 5 supplies both general bounds. | The separate finite equality test uses the three-row search. |
| Conductance values on p. 9 | The continuum model and the trial enclosures on p. 10 are checked. | The finite-volume solutions on p. 9 are a separate calculation. |
| Atlas return radii on p. 25 | [Review guide](REVIEW.md) and the public scripts and records. | The atlas-wide statistics and constrained searches remain computational evidence in this revision. |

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

### Independent checks of Results 2–11

A separate check took the **elaborated declarations** for the ten results above, including every dependency in the export, from the pinned 4.33.1 build. Five programs in the [Lean 4.36.0 Linux distribution](https://github.com/leanprover/lean4/releases/tag/v4.36.0) accepted that export. These programs check proof terms. They do not assess the match between the paper and the formal statements. The newer kernel and its hardened variant share an implementation. Counting them as two independent implementations would be misleading.

The [run record](results/lean/alternate.txt) includes the exact input digest, tool versions, checker commands, outcomes and a compatibility failure in the additional Lean4Lean importer. The [helper](tests/alternate_kernels.py) inspects the export for all ten theorem names with proof values and the three permitted axioms. For a repeat run, build [lean4export at this revision](https://github.com/leanprover/lean4export/tree/15f6055e299ad5b89345e533cc2192f4cc00f659) using the project toolchain. Supply the full executable path in the first command. Supply the 4.36 Linux bin directory in the second, copying the export directory to the other machine if necessary.

```text
python -B tests/alternate_kernels.py export build/export --exporter /path/to/lean4export
python -B tests/alternate_kernels.py check build/export --bin /path/to/lean-4.36.0-linux/bin
```

The export is several hundred megabytes. Rebuilding it can change serialization order and the digest. The check reads the same export for every program. The original dependency pin and the fresh whole-project replay are separate from this experiment.
