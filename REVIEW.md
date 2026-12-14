# Review guide

This study concerns finite binary masks and two ideal measurements. In the optical model, equal cells scatter coherently with a common single-cell factor and zero background. The data are the squared magnitude of the Fourier amplitude divided by that factor's power where it is nonzero. In the electrical graph, a path uses occupied cells sharing edges in the plane or faces in space. It cannot wrap. The two electrode faces match site by site before defects. The continuum comparison uses a different, explicitly specified two-phase equation.

The central scientific question is how far these assumptions let the measurements disagree, and how the disagreement changes after a known bound on the number of fabrication errors. The negative answer for clean data alone is part of a much older literature on homometry and pair statistics. The paper investigates matched contacts, robustness, minima, changed-label recovery and the cost of imposing them together.

The [current Lean proof guide](PROOFS.md) gives the statement for each numbered theorem and describes the checks added since the original publication.

## Claims and evidence

| Pages | Claim to try to falsify | Main evidence | Remaining dependence |
|---|---|---|---|
| 2–4 | A and B have the same intensity for every frequency but opposite crossing states after any one edit to either design. One detector identifies the source given exactly one edit. | Signed products, integer histograms, all flips, sixth-root levels. Lean Concrete, Examples and Fault. | The scalar-scattering assumptions and translation from finite bits to coordinates. |
| 3, 15–18 | The minimum robust planar area is 54, with one class. Restricting to aligned direct sums gives 55. | [Lean factor reduction](lean/Diffraction/Enumeration/Finite.lean), independent searches over 712 jobs and exact witness checks. | Exhaustiveness and implementation of the searches. |
| 5–8 | Width 7s + 5 and height 3r achieve deletion distance r and addition distance s. In the three-row problem W(g) = 7g + 5 through g = 11. | Explicit paths and cuts, projected counts, parity lower bound, 121 search jobs. | Extending the equality to all g is a conjecture. |
| 9–10 | For the 26 × 9 pair at conductivity contrast one million, the conductance ratio is in [52,657.716, 52,771.199]. | [Lean enclosures](lean/Diffraction/Recovery/CertifiedFields.lean) and 32 rational trial energies. Recheck independently via [certify.py](src/certify.py). | Physical assumptions and the choice of admissible functions on the original domain. |
| 11–12 | Spatial minima are 60, 64, 70 and 72 for the four indicated tests. A cross-shaped replacement separates diagonal near contacts. | Both engines agree on each of 1,158 spatial jobs. Concrete 3D checks, geometric proof and 25 numerical contact cases. | The all-axes and corner conditions differ. The three-dimensional minimum requires two nontrivial transverse extents. |
| 13–14 | A centered reference limits clean ambiguity. A particular external point reference permits exact recovery with two powers at one frequency. | Laurent identities, parity recurrence, Lean Algebra and Decoder. | Exponential precision. Distinct exact values need not be resolvable by an instrument. |
| 19–20 | The known 6 × 9 pair gives 52,579 different spectra among 52,580 labels through radius three. The minimum nonzero RMS distance is √8. Four edits can restore the ambiguity. | [Lean classification](lean/Diffraction/Returns/Result10.lean), [the nine exact squared distances](lean/Diffraction/Margin/Table.lean), [sharp recovery thresholds](lean/Diffraction/Margin/Decision.lean), a complete distance scan, a separate Euclidean-tree check and explicit witnesses. | The guarantee needs the full reduced-power grid and a restricted source class. |
| 21–24 | For arbitrary k there exist designs with area proportional to k², electrical stability through k defects, and minimum separation greater than √2 k, apart from the two clean readings. | Horizontal matrix specialization, two counting arguments, autocorrelation expansion and integer energy. [General.theorem11](lean/Diffraction/General/Theorem11.lean) proves the complete existence and decoding statement. [Double](lean/Diffraction/Double/Theorem.lean) verifies the 54,992-label example. | Read the specialization and assembly directly. The existence proof has a large constant and does not provide a fast decoder. |
| 25 | Across the atlas the first positive optical return occurs at three, four or six changes. Preserving equal contacts and opposite states can require nine or ten. | Exact return checks, contact partitions to eight edits, unconstrained subbox enumeration, explicit witnesses. | Search coverage and rejection filters. A return measures edits per mask, taking the larger count. |

## Useful independent checks

* Construct ordered differences directly from the coordinates. A Fourier transform padded to 11 by 17 gives an equivalent test for the small planar pair. An unpadded transform loses displacement information. A plotted heat map alone supplies no equality proof.
* Verify that each allowed edit set is a set of **distinct** sites. The number of labels through radius three is twice the sum of the first four binomial coefficients of order 54. Remove sites 0 and 47 from both designs. The squared distance is eight. At the midpoint of the two spectra either source can be responsible at RMS error √2. The open error bound matters.
* For the four-edit example flip positions 2, 3, 27, 32 on A and positions 20, 21, 45, 50 on B. The two new spectra agree with each other. They differ from the original clean readings. The two edited masks still match contacts and disagree electrically.
* Read results/atlas.json as a one-based list in the paper and a zero-based array in code. Each entry includes the shape, two bit strings, minimum cut and repair, counts, orbit size and further path restrictions. A reflected pair is equivalent only when the transformation is simultaneous and preserves the chosen electrode axis.
* Check results/summary.json against the job counts. Empty jobs matter. For any modular filter, a false collision must add work. It cannot justify accepting a witness without comparing the complete integer data.
* Check the independent voltage and reciprocal-voltage boundary values in results/trial_fields.zip. A single admissible potential gives only one side of an energy inequality. The dual field supplies the other. The bound for the smallest 6 × 9 pair is deliberately much wider.
* To audit the proof assistant, inspect the [statements](PROOFS.md) and [current logical dependencies](results/lean/index.txt) and rerun the fresh kernel. Counting declarations says nothing about which hypotheses were assumed. In particular, none of the search minima has been imported as an axiom.

## Open research directions

1. Prove the three-row width conjecture for all gaps or find a smaller construction.
2. Replace the large probabilistic layout with compact deterministic designs and an efficient decoder. Even k = 1 in that proof uses over 113 million sites.
3. Optimize a measurement design at fixed photon budget and with calibration uncertainty. The RMS norm used here measures absolute error in reduced power units.
4. Test fabricated devices with known finite thickness, interface resistance, imperfect contact, optical background and multiple scattering. Check both clean and changed samples under a predeclared noise model.

No external review, field measurement or priority determination is implied. Sources are linked on the last page of the paper.
