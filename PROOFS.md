# What Lean checks in Diffraction twins

Read the [50-page second edition](output/pdf/diffraction-twins.pdf) beside the [printed statements and definitions](results/lean/statements.txt). This is a guide to the hypotheses as well as the conclusions. [Page 18](output/pdf/diffraction-twins.pdf#page=18) gives an example of how a search becomes a proof. The [first edition](https://github.com/academiccomeback/diffraction-twins/releases/tag/v1.0.0) remains available with its original 85 dependency queries.

The mathematical results numbered 1–15 have Lean proofs. The formal development includes existence arguments, analytical inequalities, universal lower bounds and finite classifications. There are three important limits.

- For three-row patterns the equality $W(g)=7g+5$ is proved for $1\leq g\leq 11$. The bounds of Theorem 5 hold for all positive $g$. The proposed equality for larger $g$ is an open question. No theorem assumes it.
- Theorems use the definitions in the formalization. For example, the optical intensity is a particular squared Fourier magnitude. The simulations on pages 31–47 deliberately change that model.
- Simulated frequencies, computational timings, historical search counters and interpretations of prior research are different kinds of evidence. Where code checks an aggregate of recorded data, the conclusion is about those data. The proof of a mathematical minimum requires an exhaustive logical argument and is independent of reported runtimes.

Start with [Statements.lean](lean/Statements.lean) for 241 statements and 46 definitions in paper order. The [index](results/lean/index.txt) locates supporting lemmas. Each line headed `theorem` lists its module, full name and allowed axioms actually used. The [project root](lean/Diffraction.lean) imports all the proofs. None of the generated certificates needs a trusted Python or C++ oracle.

## Where to read each statement

All names below start with `Diffraction.`. Follow the links to inspect the hypotheses, especially the definitions of a signal, an edit, a crossing and a continuum field.

| Paper | Entry point | What is proved |
| --- | --- | --- |
| Result 1, pp. 2–3, 11 and 15–18 | [Enumeration.result1](lean/Diffraction/Enumeration/Optima.lean) | The six least sizes are 54, 55, 60, 64, 70 and 72. The same file gives the minimizers, the planar direct-sum distinction and the complete classification in the stated range. |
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
| Result 12, p. 27 | [Twelfth.grid_optimal](lean/Diffraction/Twelfth/Main.lean) | Among 144 directions no singleton suffices. The two axial directions attain the best pairwise minimum gap. [OneSample](lean/Diffraction/OneSample.lean) proves the separate, off-grid one-spot example. |
| Result 13, p. 28 | [Twelfth.Four.separation](lean/Diffraction/FourSamples.lean) | The two diagonal readings increase the gap to $\sqrt3-1$. The proof gives an attaining pair, the comparison with the two axes and uniqueness below half the gap. |
| Theorem 14, p. 29 | [Twelfth.Copies.rectangular](lean/Diffraction/FaultCone.lean) | For finite rectangular arrays, one exact point can resolve all edits arbitrarily close to the origin. [ArrayOrders](lean/Diffraction/ArrayOrders.lean) proves complete loss of copy information at grid orders. |
| Result 15, p. 30 | [Twelfth.Tenths.tolerance](lean/Diffraction/SixReadings.lean) | A 3 × 3 panel has 973 answers, with six-spot gap $(\sqrt3-1)/9$. The file proves the matching obstruction at half the gap and a separate one-point design. |

### How Result 1 rules out smaller patterns

The first issue is quantification. [Thresholds](lean/Diffraction/Enumeration/Thresholds.lean) describes the six minima as least elements. The inputs are finite patterns in the indicated boxes, with coincident contacts, direction and edit conditions as specified. The general lower bounds do not assume the boxes have no padding. For classifying the atlas, [Joint](lean/Diffraction/Enumeration/Masks.lean) requires the **union** of both designs to reach both faces along each coordinate. It does not require a common corner. The passage to a tight box is part of the argument.

1. [Grid](lean/Diffraction/Enumeration/Grid.lean) encodes sets as integers and recovers them. [Physical](lean/Diffraction/Atlas/Physical.lean) relates the predicates being tested to lag counts and electrical paths. The proof must justify a rejection as well as a surviving example.
2. [Factors](lean/Diffraction/Enumeration/Factors.lean) and [Parity](lean/Diffraction/Enumeration/Parity.lean) prove the signed factorization and parity reduction. [Finite](lean/Diffraction/Enumeration/Finite.lean), [Coverage](lean/Diffraction/Enumeration/Coverage.lean) and [Manifest](lean/Diffraction/Enumeration/Manifest.lean) explain the reduction and the recorded job counts. The C++ job schedule and the Lean proof schedule have different units.
3. [Enumeration checks](lean/Diffraction/Enumeration/Checks/) cover 105 boxes with 2,635 plans and 15,359 checked prefix blocks in 665 batches. [The generator](src/enumeration_checks.py) proposes these partitions. A batch proves its slice of the inclusion. The final assembly checks that the slices cover all eligible inputs.
4. [Census](lean/Diffraction/Enumeration/Census.lean) proves membership for every jointly tight robust pair in the range. [Optima](lean/Diffraction/Enumeration/Optima.lean) proves the converse and uniqueness of the representative. Its `classification` accepts either ordering of the transverse axes. The enumeration covers 262 classes and 1,906 oriented pairs. The planar range is through 55 sites, the spatial range through 72 sites. Spatial here requires both transverse extents at least two.
5. [Explicit witnesses](lean/Diffraction/Concrete.lean), the exclusion of smaller candidates, and the tie classification give the six minima. In particular 54 is an **area**. Each design there occupies 27 squares. The extra restriction of an aligned direct sum raises the least area to 55.

The spatial minimum of 60 is for face steps. Demanding all axes in every conducting route gives the two separate minima of 64 before edits and 70 with edit robustness. The 72 test lets the open design use diagonal steps even after an edit. [Sharp](lean/Diffraction/Routing/Sharp.lean) checks sharpness in the tile example.

### Width and construction

[Minimum](lean/Diffraction/Family/Minimum.lean) and [FiniteTable](lean/Diffraction/Family/FiniteTable.lean) supply the finite equalities and uniqueness through eleven gaps, including the count of 22 oriented hits. [Small](lean/Diffraction/Family/Small.lean) treats the small full-row problem. [RowRecord](lean/Diffraction/Family/RowRecord.lean) distinguishes the count of 285 admissible profiles from arithmetic on the recorded visit and leaf totals. The [width generator](src/width_certificates.py) can be run in check mode.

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

The continuum statement uses admissible square-integrable fields with the indicated partial derivatives, absolute continuity on almost every coordinate line and matching traces where cells meet. The prescribed end voltages are 0 and 1. [Minimum](lean/Diffraction/Recovery/Minimum.lean), [Current](lean/Diffraction/Recovery/Current.lean) and [CurrentSections](lean/Diffraction/Recovery/CurrentSections.lean) prove attainment, uniqueness up to equality almost everywhere and the interpretation as a through-current. [ConductivityScale](lean/Diffraction/Recovery/ConductivityScale.lean) handles a common scaling of both materials. [SobolevDeterminant](lean/Diffraction/Recovery/SobolevDeterminant.lean) and [SobolevDual](lean/Diffraction/Recovery/SobolevDual.lean) prove the integral identity and enclosure with this regularity. The proof does not postulate a classical contour integral for rough boundary data.

The finite-volume calculation on page 9 is a separate discrete problem. [VolumeCertified](lean/Diffraction/Recovery/VolumeCertified.lean) proves the rounding bounds for the four displayed ratios at the stated mesh scales, by certifying discrete fields. [VolumeDiagnostics](lean/Diffraction/Recovery/VolumeDiagnostics.lean) checks reported diagnostics for the 350 solves. The eight continuum enclosures require their own argument even if consecutive discrete solutions agree closely.

### First returns across the atlas

A return is an edited pair of equal intensity, with at least one nonempty edit. Its radius is the larger of the two edit counts. The constrained version also requires equal contacts and the opposite electrical states. The edit locations on the two sources can be different.

[Atlas.return_table](lean/Diffraction/Atlas/AllReturns.lean) proves the table on page 25. The quantification is over coordinate sets. [Interpret](lean/Diffraction/Atlas/Interpret.lean) and [Physical](lean/Diffraction/Atlas/Physical.lean) give the meaning of the predicates. [ContactEdits](lean/Diffraction/Atlas/ContactEdits.lean), [Case82](lean/Diffraction/Atlas/Case82.lean), [P25Lower](lean/Diffraction/Atlas/P25Lower.lean) and [Exceptional](lean/Diffraction/Atlas/Exceptional.lean) cover the contact constraints and hard exclusions.

| First optical radius | Classes | First matches | Matches retaining contacts and the electrical distinction | Classes with such a match |
| ---: | ---: | ---: | ---: | ---: |
| 3 | 241 | 3,480 | 3,118 | 241 |
| 4 | 16 | 215 | 112 | 16 |
| 6 | 5 | 951 | 6 | 3 |

The constrained first radii 3, 4, 6, 9 and 10 occur in 241, 16, 3, 1 and 1 classes. For the two exceptional cases the theorem includes the counts of contact-matched returns through eight edits, 264,144 and 208,494. Having equal contacts alone is insufficient.

### Exact sensor statements and their limits

The [grid calculation](lean/Diffraction/Twelfth/Main.lean) uses exact power values in the real quadratic field generated by $\sqrt3$. A finite cover supplies a common close pair for any choice of two grid points. The [decision theorem](lean/Diffraction/Twelfth/Decision.lean) and [off-grid example](lean/Diffraction/OneSample.lean) separately treat the strict error limits. The grid optimum says nothing about a continuously optimized detector. [CellIntegral](lean/Diffraction/CellIntegral.lean) proves the rectangle integral, translation and the relation between square pixels and reduced powers.

On a finite panel, [UniqueFault](lean/Diffraction/UniqueFault.lean) excludes the remaining reflection symmetry. [FaultCone](lean/Diffraction/FaultCone.lean) constructs the arbitrarily near-axis resolving point. For the particular 3 × 3 panel, [Tenths](lean/Diffraction/Tenths.lean) and [PanelGaps](lean/Diffraction/PanelGaps.lean) control the exact additional cross terms. [SixReadings](lean/Diffraction/SixReadings.lean) proves both the six-spot threshold and the exact single-spot separation at the specified angle. The nearly coincident count distributions are a practical caution about finite precision.

For photon draws, perturbed edges, wave calculations, numerical controls and the separate scoring rules, see the [inspection guide](INSPECTION.md). The experimental percentages are checked against saved counts in [inspection_tables.py](tests/inspection_tables.py). They are estimates for a specified simulation. The [wafer study](WAFER.md) gives the assumptions and diagnostics for pages 32–47, from Maxwell's equations to simulated exposures and currents. Its [record checks](tests/wafer_records.py) and [numerical controls](tests/wafer_replay.py) run separately from Lean. The physical models require experimental validation.

## Repeat the checks

With the [pinned toolchain](lean/lean-toolchain) on PATH, run these commands from the repository root.

```text
python -B release.py verify
python -B reproduce.py cache
python -B reproduce.py lean
```

The last command builds [Diffraction](lean/Diffraction.lean) with Lake, runs the [original queries](lean/Audit.lean), regenerates and compares the dependency index and the printed statements, and invokes the Lean kernel checker. The repository contains the source and text records. Compiled objects and third-party caches are regenerated locally.

| Check | Coverage | Record |
| --- | --- | --- |
| Stock Lake build and per-module kernel replay | All 1,496 project modules including the root | [Final Lake build](results/lean/build-current.txt) and [module replay](results/lean/modules-current.txt) |
| Dependency audit | Theorem dependencies in all project modules, including private helpers | [24,580 public entries](results/lean/index.txt) |
| Page concordance | 241 statements and 46 definitions, in the order of the paper | [Live Lean output](results/lean/statements.txt) |
| Additional empty-environment replay | 60 import groups covering 1,458 distinct project modules and their dependencies | [Group records and source digests](results/lean/fresh-current.txt) |

[ProofAudit.lean](lean/ProofAudit.lean) rejects project axioms and checks the transitive dependencies of theorems against `propext`, `Classical.choice` and `Quot.sound`. It prints public theorem entries, including generated certificates and supporting lemmas. [lean_index.py](tests/lean_index.py) checks that the module list covers the source tree. These totals measure the formal development. There are fifteen numbered mathematical results in the paper.

[lean_modules.py](tests/lean_modules.py) replays each module from its own imports in a separate process to bound accumulated memory use. It compares the source tree with the compiled modules before starting. For 1,493 targets it calls `leanchecker -v` directly. Three names also select their descendants in the command-line interface. For `Diffraction`, `Diffraction.Atlas.Case82` and `Diffraction.Optics`, a temporary Lean file imports the pinned `LeanChecker` and calls its `replayFromImports` on that exact name. The runner checks the exit status, target name and diagnostic stream for every process. To run the recursive checker in one process instead, add `--single-process` to `reproduce.py lean`.

In the additional pass, [lean_fresh.py](tests/lean_fresh.py) creates temporary wrappers containing only imports and invokes `leanchecker --fresh` for each wrapper. The 37 other modules and the root include joins of large branches. The full per-module checker covers them. A single empty-environment replay of the entire graph is an optional, more resource-intensive configuration. The group log records separate runs.

For a shorter review after fetching dependencies use any of these commands.

```text
python -B reproduce.py inputs
python -B reproduce.py lean -j 1 --fresh none
python -B tests/lean_fresh.py list
python -B tests/lean_fresh.py replay Short
python -B tests/lean_index.py --live
```

The first command checks the code-to-data correspondence in [lean_inputs.py](tests/lean_inputs.py). It compares the width and enumeration records, the transported fields, the edit classifications and the margin certificates. It also regenerates 240 Lean sources in a temporary tree and compares bytes. The second command still builds and replays the entire project. It omits the additional grouped pass. The last two commands need the compiled project. For a quick check with no Lean installation, `python -B reproduce.py check` inspects the archived records.

Kernel checking establishes the formal statements under their definitions. Independent review of the translation, hypotheses and scientific interpretation remains valuable.

### Independent checks of Results 2–11

An earlier snapshot also has two cross-checks with narrower scope. First, [lean4lean in per-module mode](results/lean/matched.txt) accepted all 205 modules below the import-only root of [the earlier public tree](https://github.com/academiccomeback/diffraction-twins/tree/919aba59eaf202e6fc45f8094c442fc950122d93) with a matching 4.33.1 setup. This says nothing about modules added or changed later.

Second, an export took the **elaborated declarations** for Results 2–11, including every dependency in the export, from the pinned 4.33.1 build. Five programs in the [Lean 4.36.0 Linux distribution](https://github.com/leanprover/lean4/releases/tag/v4.36.0) accepted that export. These programs check proof terms. They do not assess the match between the paper and the formal statements. The newer kernel and its hardened variant share an implementation. Counting them as two independent implementations would be misleading.

The [run record](results/lean/alternate.txt) includes the exact input digest, tool versions, checker commands, outcomes and a compatibility failure in the additional Lean4Lean importer. The [helper](tests/alternate_kernels.py) inspects the export for all ten theorem names with proof values and the three permitted axioms. For a repeat run, build [lean4export at this revision](https://github.com/leanprover/lean4export/tree/15f6055e299ad5b89345e533cc2192f4cc00f659) using the project toolchain. Supply the full executable path in the first command. Supply the 4.36 Linux bin directory in the second, copying the export directory to the other machine if necessary.

```text
python -B tests/alternate_kernels.py export build/export --exporter /path/to/lean4export
python -B tests/alternate_kernels.py check build/export --bin /path/to/lean-4.36.0-linux/bin
```

The export is several hundred megabytes. Rebuilding it can change serialization order and the digest. The check reads the same export for every program. These supplemental runs do not extend to the new census or the detector results. The primary checks for this edition use the pinned 4.33.1 toolchain.
