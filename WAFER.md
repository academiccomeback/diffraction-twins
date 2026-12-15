# What changes on a wafer?

[Paper, pages 32–47](output/pdf/diffraction-twins.pdf#page=32) · [Open the experiments](https://diffraction.academiccomeback.com/) · [Scalar starting point](INSPECTION.md) · [Proof guide](PROOFS.md) · [Replay instructions](#replay)

Two drawings, A and B, have the same single-scattering intensity in every direction. A carries current from left to right through shared edges. B has no such path. The [proofs](PROOFS.md) specify the geometric, optical and electrical assumptions behind those statements.

Three questions change the experiment.

1. **Can a reflection tell the originals apart?** Put the drawing on a stack of materials. Fields reflected by the wafer and fields scattered by other ridges alter the electric field inside each ridge. An order that tied in the scalar proof can then be brighter for B.
2. **Can a camera locate a missing square?** Suppose we know the drawing and which local square is missing. Only its copy is unknown. A guess succeeds once in nine on average. An excellent detector in a scalar search can lose to a simple pair of fixed directions after depth, illumination and noise enter the calculation.
3. **Does a drawing still conduct when printed?** A few nanometers can bridge a corner of B. On A, even the resistance of the original conducting path depends on how the current enters the film.

All three answers below come from **simulations**. Published data supply some material and detector inputs. We have no fabricated specimen or calibration exposures for these masks. The Lean development covers the mathematics in the first part of the paper. It makes no assertion that the later floating-point calculations predict a manufactured device to a specified tolerance.

## From one cell to one panel

All lengths below are in nanometers unless explicitly stated. A period is a 12 × 12 array of square cells on a 100 nm pitch. The 6 × 9 motif starts in column 3, row 1 using zero-based indices. +x points along the columns and +y along the rows. The two pristine motifs each contain 27 cells.

| Geometry | Input | What changes |
| --- | --- | --- |
| Infinite array | A or B repeated every 1,200 nm | Stack, material, wall profile, incidence and solver |
| Finite panel | Nine copies of A on a 3,600 nm square | Exactly one deletion at **local** (2, 2), in copy 1–9 in reading order |
| Conductor | One 6 × 9 motif with nine contacts | Lateral contour, resistivity profile and injection through the top or thickness |

The electrical and optical conductor calculations start from the very same binary footprints. Optics repeats the period without contacts. Current uses a finite contacted motif. The two boundary-value problems are separate. In the earlier [coupon study](INSPECTION.md), a fault can be in either motif at any site. Its success rates answer a harder question under a simpler optical model.

## Stack and two electromagnetic methods

Take the real part of the complex field times $\exp(-i\omega t)$. Light of vacuum wavelength 632.8 nm enters from air. The default ridges are 80 nm high, directly on 100 nm of silica above semi-infinite silicon. We use linear, isotropic, nonmagnetic media and $\varepsilon_r=(n+ik)^2$.

| Region | Index and interpretation |
| --- | --- |
| Silica | 1.46 for both the spacer and the alternative low-index ridges, drawn from [a thin-film measurement](https://www.mdpi.com/2079-4991/15/13/958). |
| Silicon nitride | 2.00 for the baseline, with 1.89 as a lower example. [The deposition study](https://link.springer.com/article/10.1007/s40094-019-00354-4) used GaAs substrates. We do not assume every deposited film has the same index. |
| Silicon | $3.88163+0.01896923i$ from [KLA's typical-sample data](https://www.filmetrics.com/products/instruments/refractive-index-database/si/silicon). The loss sign is for the time dependence above. |
| Alternate silicon | Linear interpolation at 632.8 nm from 630 and 640 nm at 300 K, [Green](https://doi.org/10.1016/j.solmat.2008.06.009), [tabulated data](https://raw.githubusercontent.com/polyanskiy/refractiveindex.info-database/master/database/data/main/Si/nk/Green-2008.yml). |
| Alternate thermal oxide | 1.46266308 from linear interpolation between 620 and 640 nm, [White et al., Table IV](https://tsapps.nist.gov/publication/get_pdf.cfm?pub_id=911553#page=4). Their samples were silicon photodiodes. |

**Fourier modal calculation.** [wafer_rcwa.py](src/wafer_rcwa.py) uses grcwa with integrated Fourier coefficients and $(2h+1)^2$ transverse modes. Direct multiplication and the [inverse rule](https://doi.org/10.1364/JOSAA.14.002758) treat discontinuities differently after truncation. The inverse calculation inverts the truncated reciprocal-permittivity matrix strip by strip normal to a wall before the orthogonal projection. In a one-dimensional control we can check that matrix independently. For either rule, outgoing air power plus power entering silicon should sum to unity when the patterned region is lossless.

The two anchors use $h=7,9,13,17,19,21$. A further 25 conditions at $h=9,13$ change one input at a time. We vary ridge height, spacer thickness, lateral bias and ridge index. We approximate a 3 nm taper with two, four and eight slices and change the incidence angle to 2° at eight azimuths. Both incident polarizations are recorded for both drawings. Compare the same order throughout, including as its direction moves. At normal incidence $(0,1)$ points to transverse direction cosines $(0,632.8/1200)$. Divide parts per million by $10^6$ for the incident power fraction.

**Grid in time and space.** [wafer_fdtd.py](src/wafer_fdtd.py) and [wafer_steps.cl](src/wafer_steps.cl) implement [staggered electric and magnetic fields](https://doi.org/10.1109/TAP.1966.1138693) with absorbing layers. The incident wave and the reflection of the bare coated wafer drive the scattered field. The silicon loss model matches a complex permittivity at the prescribed frequency. Its transient response does not predict a broadband pulse. The patterned grating is periodic laterally. The finite panel has absorbing boundaries on all sides. We change the padding and time step in separate controls.

The grid spacing ranges from 10 to 2.5 nm for periodic checks and from 10 to 4 nm for plane-wave panels. The time step gives an integer number of steps per optical period subject to a Courant limit. Fields are accumulated over six periods after a smooth turn-on. Intermediate samples and longer runs test settling. The repeated dielectric relief runs end at period 76. The main finite calculations stop after 42 or 56 periods. The time steps use single precision and the optical reductions use double precision.

**How to judge agreement.** Compare the bare and uniform stack to a planar transfer calculation, both continuous and with the same spatial discretization. Compare periodic orders extracted in air to radiation computed from the ridge polarization currents. Check sums of powers and individual orders separately, then vary the mesh and compare the two solution methods. Agreement of the sums alone says little about a weak order. None of these tests proves convergence. [Controls](results/wafer/controls.json) and [record checks](tests/wafer_records.py) give the actual diagnostics.

For oxide relief on the finest 2.5 nm grid, order $(0,1)$ receives 1,355.36 and 1,865.34 ppm of the incident power from A and B, averaged over both input polarizations. The corresponding nitride results are 3,224.31 and 7,721.96 ppm. The [five grids on page 33](output/pdf/diffraction-twins.pdf#page=33) give 320 individual comparisons over four gratings, two incident polarizations and eight noncentral orders. The largest difference between radiation from the currents and power sampled in air is 0.516 ppm. Moving the final six-cycle observation interval from cycle 56 to cycle 76 shifts an air reading by up to 3.562 ppm. The change in nitride A between the 4 and 2.5 nm grids in the displayed order alone is about 34 ppm. Checking where the outgoing light is read and how long we wait would have missed that larger effect.

There is a useful warning even before considering noise. With the direct Fourier calculation at $h=13$, changing the spacer from 100 to 150 nm increases the brightness ratio in $(0,1)$ from about 3.2 to 8.7. The brighter reading falls from 7,934 to 1,086 ppm. With the inverse rule the same ratios are 2.23 and 4.75. Across 27 settings, two rules and both shared cutoffs (9 and 13), B is brighter in all 108 comparisons. A larger ratio can leave fewer photons with which to make the decision.

## What reaches a detector?

**Illumination.** A plane wave delivers the stated expected photon count through the panel area. For a focused exposure the default budget is over the entire beam. We synthesize two orthogonal fields with transverse weights $\exp[-(\pi w/\lambda)^2|q|^2]$ inside $|q_x|,|q_y|\le 0.26$. A phase factor shifts the beam. Propagation to the oxide accounts for defocus. Each plane wave has its own longitudinal component, reflection coefficient and propagation phase. We sum the complex fields before taking powers. The two incident polarizations are incoherent and normally have equal weight.

With the waist at the oxide and $w=3\,\mu\mathrm m$, 59.27% of the power crosses the square panel. Moving by $(150,-100)$ nm gives 59.01%. To compare the same mean on target, the rows ending in `-area` increase the photon budget by the inverse of the calculated fraction. The [flux integral](src/wafer_beam_flux.py) includes interference terms and rectangular sinc factors. It checks the 32-node quadrature against 64 nodes. The independent [port checks](tests/wafer_port_controls.py) exercise the conversion between induced currents and radiated power.

**Edges.** [wafer_beam.py](src/wafer_beam.py) rasterizes the union of squares on a 1 nm grid. For the rounded case the threshold is 0.5 on a Gaussian blur of standard deviation 8 nm. For a displacement field $u$, the local threshold is $\Phi(-u/\sigma)$, the blurred half-plane response. To generate the field, smooth white noise with a Gaussian of width $L/\sqrt 2$, using periodic boundaries, then center, rescale and add the bias. Here $L$ is the nominal correlation length. The first rough panel uses $L=40$ nm and 2 nm root mean square displacement. The resulting contour near a corner can be very different from a translated straight edge. The same random field is used for the clean drawing and all nine edits at a given setting.

For the first rough panel the center edit removes 8,965 square nanometers, with 53 outside the intended square. Rounding alone removes 10,000 with 104 outside. [The raster samples](results/wafer/edges.json) preserve this distinction. An early threshold linearization failed a check on remote changes in three proposed settings. We corrected the threshold before running the combined tests and regenerated the rough pilot. See the [resolution note](results/wafer/refinement.md). The finer raster defines the input to a subcell averaging rule. It does not give the field solver 1 nm optical resolution.

**Two collection models.** In the first, integrate power over squares of half-width 0.018 in the transverse direction cosines. Change the width and quadrature separately. Use Poisson statistics with full throughput. In the second, an ideal sine-condition objective of numerical aperture 0.8 puts the first order 120 pitches from the center on a square sensor grid. A square stop covers $|q_x|,|q_y|\le 0.30$. A red site at the origin would see about 55,002 electrons in the worked example without the stop. The model assumes perfect rejection. It excludes aberrations, pixel cross-talk, imperfect focus calibration outside the specified offsets, blooming and correlated stray light.

The idealized sensor borrows values from a color Blackfly S camera. We use [the Teledyne FLIR EMVA report](https://www.eureca.de/files/pdf/optoelectronics/flir/BFS-U3-51S5-BD2-EMVA-Imaging.pdf) and [model specifications](https://www.teledynevisionsolutions.com/products/blackfly-s-board-level/?model=BFS-U3-51S5C-BD2). The pixel pitch is 3.45 µm. We use a red quantum efficiency of 44.12% at 630 nm as a proxy at 632.8 nm, a well capacity of 11,121 electrons and temporal read noise of 2.53 electrons rms. The relay, 60% throughput, one dark electron per frame and $2\times 10^{-8}$ background fraction per site before optical losses are **assumptions**. We have no raw calibration frames from this camera.

Each window uses a 5 × 5 group of red sites with two physical pitches between neighboring red centers. The calculation integrates each site's area on a 3 × 3 quadrature and checks it against 5 × 5. All sites used together are disjoint. The one-window tilt and vertical windows can overlap and are evaluated separately. We retain individual sites or sum each group of 25.

| Layout in the files | Centers in physical sensor pitches |
| --- | --- |
| `tilt` | (2,118), the nearest red center for the alternative single direction |
| `grid` | (120,0), (0,120), (120,120), (120,−120) |
| `tenths` | The grid plus (144,0), (0,144) |
| `designed` | The grid plus (0,156), (84,60) |

### What changes when we refine the grid?

For a plane wave, compare the six original windows on [page 35](output/pdf/diffraction-twins.pdf#page=35). The signal in each window is its power with a square missing minus its power on the intact panel. Each row gives three maxima over the six windows, all in parts per million of incident power. Each maximum uses absolute values and can come from a different window.

| Missing square | Change in power, 5 to 4 nm | Signal at 4 nm | Change in signal, 5 to 4 nm |
| --- | ---: | ---: | ---: |
| None | 0.8393 | — | — |
| Upper left copy | 0.7974 | 7.2069 | 0.0418 |
| Center copy | 0.7931 | 5.9289 | 0.0494 |
| Lower right copy | 0.7998 | 7.6061 | 0.0395 |

Both grids use cycle 42. Moving the observation from cycle 32 to 42 on either grid shifts any of these readings by less than 0.000011 ppm. The spatial discretization matters more here. Much of its effect is common to the intact and edited patterns, so subtracting an intact reference reduces the sensitivity. This check covers three positions under a plane wave. The [later test](#calibration-and-transfer) asks whether an earlier image also helps when we must split the available light between two exposures and include noise.

To reproduce the table, read `counts` entries 0 through 5 of [panels.json](results/wafer/panels.json), average the two polarization powers and multiply by a million. The [record check](tests/wafer_records.py) computes each signed difference before taking its absolute value.

## How a reading becomes an answer

Let $p$ be the optical power fraction integrated over a red site and $N$ the nominal incident photons for an exposure. Split it across $F=\lceil N/10^9\rceil$ frames. With the default assumptions the mean electrons after summing frames are

$$
\mu = N(0.60)(0.4412)(p+2\times 10^{-8})+F.
$$

The [camera simulation](src/wafer_camera.py) samples Poisson charge, clips at the well capacity and adds independent normal read noise. When the peak expectation plus 12 shot-noise standard deviations lies below capacity, independent frames are combined by Poisson additivity and the Gaussian variances are added. A separate 12-bit sensitivity case uses a 64-code pedestal and 2.88 electrons per code. It removes the variance of ideal uniform rounding from the assumed read variance before quantization.

For each candidate and each entry $u$ of the measurement vector let $v$ denote the read variance, $x$ the observed charge and $\mu$ the predicted charge. The score to maximize is

$$
\sum_u\{(x_u+v)\log(\mu_u+v)-(\mu_u+v)\}.
$$

Here $v=F(2.53)^2$ per site, multiplied by 25 for a sum of 25. At zero read variance this gives the Poisson decision rule. For nonzero read variance the shift approximates the effect of electronics on the likelihood. We use the actual noise samples in the test. Ties go to the first candidate.

**Follow one exposure.** [one.json](results/wafer/one.json) starts from a hole in the center, copy 5. Its six measured sums, rounded to electrons, are 46,616, 5,577, 8,673, 15,422, 731 and 222. The unrounded values pick copy 5, then copy 6, then copy 4. The record includes the full prediction bank, every loss and the seed. The fastest check is to evaluate the score above on those values. Adding the same constant to all candidate losses preserves their order.

**The search and its reversal.** We fixed the extra pair by searching 36,856 pairs of candidate windows under a uniform thin screen. The criterion maximizes the smallest squared distance between square roots of expected window signals. Implementations and controls are in [wafer_design.py](src/wafer_design.py). The search found a much larger worst-pair distance than the two tenths windows. A second search with the larger stop retained 248 candidates and returned the same pair.

Here is the matched test on a 10 nm grid with $10^9$ expected photons across the centered beam, 8,192 exposures per position. The encoder and decoder use the same simulated powers. Each number is for localization conditional on the stated fault.

| Window choice | Six or four sums | Retaining every red site |
| --- | ---: | ---: |
| Four on the grid | 26.00% | 50.50% |
| Six from the search | 58.40% | 74.29% |
| Six using tenths | 78.65% | 87.79% |

Why does the supposedly better pair lose? The [diagnostic](src/wafer_explain.py) follows the hardest pair through illumination, scattering and noise. The minimum square-root distance **squared** for the selected six versus tenths falls from 7.94 versus 1.65 on the uniform scalar screen to 0.730 versus 0.909 with the vector beam, even before background and electronics. Absolute scales differ across models. Compare the two layouts within a model. At (84,60) the average window gets just 72 signal electrons and 157 background electrons. Subtracting the mean background cannot remove its shot noise.

Using a fresh set of draws, we preserve the sampled signal and add one noise source at a time. The selected sums go from 77.46% with signal shot noise alone to 64.53% with background and 58.50% with read noise as well. The tenths sums go from 79.65% to 79.05% to 78.38%. This analysis followed the original comparison. No new choice of windows was made. It does not identify one unique cause or an optimal detector for the vector model.

### Does the scoring shortcut matter?

In a separate check we rescore the **same exposures** by numerical convolution. For a reading $x$, predicted mean photocharge plus background $\mu$ and read standard deviation $s$, sum

$$
\sum_{k\ge 0} e^{-\mu}\frac{\mu^k}{k!}
             \exp\!\left(-\frac{(x-k)^2}{2s^2}\right).
$$

The Gaussian normalizing factor is common to the candidates. Add log scores across windows or across individual sites. This checks the independent, unclipped Poisson and Gaussian model in the baseline tests. The measurement still comes from the original generator. The calculation alone cannot check the assumptions about the light or the sensor.

The [score check](tests/wafer_likelihood.py) finds the peak of the summand using the ratio of consecutive terms. It groups observations to reuse ranges of integers while keeping every measured value unrounded. With a poor prediction the peak can be many read standard deviations from $x$. An initial cutoff around $x$ failed a consistency check at the higher dose. We now cover all candidate peaks within each group and extend the range by 12 and then 18 read standard deviations on both sides, stopping at zero on the left. For the minimum, median and maximum observed readings of every site or sum, a separate evaluation starts at zero and goes beyond the largest reading and predicted mean. These numerical checks agree to within $2\times10^{-8}$ in individual log scores.

| Matched beam, one billion photons | Shifted score | Convolution | Changed choices out of 73,728 |
| --- | ---: | ---: | ---: |
| Selected sums | 58.40% | 58.36% | 208 |
| Tenths sums | 78.65% | 78.64% | 6 |
| Selected sites | 74.29% | 74.37% | 897 |
| Tenths sites | 87.79% | 87.80% | 42 |

The ranking survives. For the selected sites the 897 different answers include 405 newly correct choices, 350 newly wrong choices and 142 changes between two wrong answers. Reporting only the net gain of 55 misses this variation. Across [18 comparisons](results/wafer/likelihood.json) on the 10 nm mesh the largest absolute shift in accuracy is 0.075 percentage points. These comparisons include the rough panel with smooth predictions. At ten billion photons each score picks copy 7 in 8,184 of 8,192 center-deletion trials with the selected sums.

## Calibration and transfer

Suppose a measurement differs from the library by more than a defect would change it. With enough photons a decoder can be very confident about the wrong copy. We therefore distinguish four kinds of information.

| Test | What the rule gets |
| --- | --- |
| Matched | Every candidate mean under the actual simulated conditions, including the particular edge field |
| Fixed | Only the nominal predictions, often computed for the centered smooth panel |
| Ideal correction | The true **clean** power vector for the test setting, without any measurement noise |
| Before and after | A second, noisy exposure and a bank of predicted changes |

Let $P_r$ be the predicted measurement for deletion $r$ and $P_0$ the predicted clean image, both in power units. Given a noise-free clean image $Q_0$ of the target, the ideal correction uses $\max(0,Q_0+P_r-P_0)$ componentwise. It can remove a common bias but cannot fix an incorrect prediction of the change. This is what `paired` means in the library and test labels. The before-and-after rows instead subtract two sampled electron readings. They use the nominal predicted differences and minimize a weighted sum of squared errors with variance twice the nominal clean mean plus twice the read variance, per entry.

**A wrong answer without noise.** Consider the first rough panel with the centered beam on the 10 nm grid. Use the selected six windows. At half a billion photons per image, the signal in the third window changes from 4,571 to 4,393 electrons for the center deletion, in expectation. Its change of −178 is close to the nominal change of −193, even though the absolute readings are offset. With a billion photons on a single image, scoring the mean readings against the smooth bank chooses copy 7. The difference rule at equal total dose picks the true copy, 5. The [deterministic check](tests/wafer_records.py) evaluates all nine positions. The one-view guesses at the means are 1, 1, 1, 7, 7, 7, 1, 7, 1. The differences give all nine correct at the means. Actual exposures fluctuate, and subtracting two of them adds noise.

**Does more light help?** Use that same center deletion and the six summed windows. With smooth predictions, the one-image rule chose copy 7 in 6,604 of 8,192 trials at one billion photons. At ten billion photons, accumulated over ten frames, it chose 7 in 8,184 trials. The remaining eight answers were all copy 1. The signal becomes more repeatable as a fraction of the dose, while the prediction error persists. Even averaged across all nine locations, success fell from 20.34% to 16.66%. Now give the rule the exact rough geometry. With the higher dose, it chose copy 5 correctly in 7,888 of 8,192 center trials. This control assumes knowledge that a real inspection would have to obtain independently. The two prediction sets use separate draws of camera noise on the same simulated print.

### Equal-cost comparison

The [protocol](results/wafer/protocol.md) and [refinement plan](results/wafer/refinement.md) are internal design records, written before assessing these particular test settings. The window pairs and decoder stay fixed. We use eight multivariable stress settings and repeat the same eight on a second grid. Within each coordinate the eight values are midpoints of eight equal subintervals, permuted independently by NumPy with seed 230419.

| Variable | Interval for the strata |
| --- | --- |
| Nitride index | 1.98 to 2.02 |
| Mean edge displacement | −2 to +2 nm |
| Blur standard deviation | 6 to 10 nm |
| Displacement rms and correlation length | 1 to 3 nm and 30 to 50 nm |
| Beam radius | 2,850 to 3,150 nm |
| Signed defocus | −8 to +8 µm |
| Lateral offset, each coordinate | −150 to +150 nm |
| Sensor offset, each coordinate | −0.45 to +0.45 of a physical pitch |
| Fraction of power in x polarization | 0.45 to 0.55 |

Each setting has a fixed 0.2% rms normal variation in red-site response and each observation has a common 0.5% rms normal illumination error. The setting index $j$ runs from 0 to 7. The main field seed is $78101+j$, the independent field uses $78109+j$ and the response seed is $49000+j$. A drifting reference moves the beam by 25 nm along azimuth $45j$ degrees. The independent reference keeps the optics but changes the edge field. The decision library outside the matched control uses the nominal smooth beam. Predictions from two grid resolutions are tested against the same synthetic measurements in the refinement experiment.

At a total of $10^9$ or $10^{10}$ photons over the whole beam, a single exposure receives the full budget and each image of a pair receives half. In `camera.csv` the diagnostic pairs use the **same per-image** doses as the single-view tests, so these totals differ by a factor of two. For example, at a billion photons per image the two reference choices on the first rough panel score 39.23% for the same panel and 34.07% for another print. Each spends two billion photons. For a comparison across one and two views at equal cost, filter `challenge.csv` or `refine.csv` on `incident_total`. An independent reference is a separately printed clean specimen in this model. The before image is taken from the same simulated specimen.

For the six selected windows, sum the red sites within each window. Each number is a percentage of correctly located deletions at a total budget of one billion photons. We give each of the eight settings equal weight. The range reports the lowest and highest rates among these settings, before averaging. The fine grid is $20/3$ nm. A matched control always uses the actual predictions on the test grid.

| Reference | 10 nm | 10 nm range | Finer grid with 10 nm library | Finer grid with new library |
| --- | ---: | ---: | ---: | ---: |
| None | 22.24 | 11.11–39.33 | 22.92 | 21.94 |
| Same specimen | 28.68 | 25.72–31.50 | 28.98 | 29.07 |
| Beam displaced | 28.46 | 25.25–31.07 | 28.73 | 28.80 |
| Different specimen | 24.72 | 20.59–30.49 | 24.76 | 24.87 |
| Matched control | 53.06 | 49.33–58.82 | — | 53.44 |

At 10 nm the same-panel pair beats a single view in seven out of eight settings and beats a pair with a different specimen in all eight. At ten billion photons the mean scores for a single image, a same-panel pair and a different-panel pair are 23.48%, 54.94% and 35.16% respectively. The reference can remove a common contribution to the mean. Subtracting a different edge field leaves its own spatial pattern in the difference.

For the last two columns we simulate the test measurements on the finer mesh. The third numerical column keeps the original library. The fourth recomputes it at the finer resolution. Within each comparison we give the competing libraries identical noisy readings. The edge fields and the eight choices of nuisance parameters are the same ones used on the 10 nm grid. These repetitions probe numerical sensitivity.

### Does the second window pair still matter?

Switch from the two directions chosen by the scalar search to the original pair at a tenth of a cycle per cell (36°). Keep the other four windows, sum the same number of red sites and retain the same budget. Both layouts were specified before the transfer tests. The table gives mean percent correct using this simpler layout.

| Total photons | Test grid (nm) | Library (nm) | One view | Same specimen | Beam displaced | Different specimen | Matched |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 billion | 10 | 10 | 18.63 | 44.03 | 43.98 | 30.80 | 72.37 |
| 10 billion | 10 | 10 | 18.37 | 73.27 | 72.36 | 35.82 | 88.94 |
| 1 billion | 20/3 | 10 | 19.29 | 44.32 | 44.08 | 30.93 | 72.73 |
| 10 billion | 20/3 | 10 | 19.66 | 73.11 | 72.27 | 36.09 | 88.93 |
| 1 billion | 20/3 | 20/3 | 18.87 | 44.36 | 44.14 | 30.99 | 72.73 |
| 10 billion | 20/3 | 20/3 | 18.47 | 73.39 | 72.62 | 35.93 | 88.93 |

At a billion photons on the 10 nm grid the simpler layout scored 18.63% in a single view and 44.03% with a before image of the same specimen. In the two-image comparison it beat the search layout in all eight settings. With the finer grid and new predictions it beat the search layout in all eight again. The matched column uses the true test powers on the indicated test grid, independent of the fixed library.

**Does averaging hide a reversal?** For each setting subtract the search layout’s fraction correct from the simpler layout’s fraction correct. A positive change favors the 36° pair. Entries are percentage points at one billion photons. For each mesh the nominal predictions use that same mesh.

| Setting | 10 nm, one image | 10 nm, same panel | Finer, one image | Finer, same panel |
| ---: | ---: | ---: | ---: | ---: |
| 1 | −5.54 | +15.09 | −5.79 | +15.30 |
| 2 | −25.03 | +15.12 | −17.15 | +15.13 |
| 3 | +1.03 | +15.54 | +3.94 | +15.24 |
| 4 | +0.74 | +16.84 | +3.14 | +16.69 |
| 5 | +1.30 | +18.04 | −2.21 | +18.07 |
| 6 | −0.87 | +13.48 | +0.74 | +13.21 |
| 7 | +4.26 | +15.77 | −0.47 | +15.95 |
| 8 | −4.80 | +12.89 | −6.80 | +12.71 |

With one image at 10 nm the simpler layout wins four times, but its 25-point loss in setting 2 pulls down the mean. With a before image of the same panel its smallest lead is 12.89 points. The two layouts use the same simulated exposures within each comparison. Reproduce a cell by subtracting the two matrix traces for the same test and dose, then multiplying by 100/73,728. The [coarse](results/wafer/challenge.csv) and [finer](results/wafer/refine.csv) records call the simpler layout `tenths` and the search layout `designed`. Use `summed` with `transfer` or `before`.

### Do the predicted changes survive mesh refinement?

Compare optical power at the red sites before any detector response, gain variation or noise. For each setting we use the same two polarization weights on both meshes. Each window sums 25 sites. The power vector has 60 entries, six per panel for the intact case and the nine deletions. Subtract the six intact values from each edited panel to obtain a 54-entry signal vector.

For both vectors take the Euclidean norm of the change between meshes divided by the norm on the finer mesh. Values below are percentages. Maxima of the absolute changes for the search layout are in parts per million of total incident beam power. The [reproduction check](tests/wafer_challenge_checks.py) also prints the absolute maxima for the 36° layout.

| Panel | Mesh change (nm) | Max power shift (ppm) | Max signal shift (ppm) | Power (%) | Signal (%) | 36° power (%) | 36° signal (%) |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Smooth | 10 → 20/3 | 0.824 | 0.058 | 0.82 | 3.93 | 0.83 | 3.24 |
| Smooth | 20/3 → 5 | 0.335 | 0.024 | 0.29 | 1.70 | 0.29 | 1.38 |
| Rough | 10 → 20/3 | 1.794 | 0.026 | 1.10 | 1.88 | 1.09 | 1.73 |
| Rough | 20/3 → 5 | 0.768 | 0.010 | 0.44 | 0.55 | 0.44 | 0.52 |
| Setting 1 | 10 → 20/3 | 1.817 | 0.023 | 1.18 | 1.44 | 1.18 | 1.41 |
| Setting 2 | 10 → 20/3 | 1.867 | 0.023 | 1.15 | 1.49 | 1.15 | 1.40 |
| Setting 3 | 10 → 20/3 | 1.870 | 0.025 | 1.13 | 1.93 | 1.13 | 1.72 |
| Setting 4 | 10 → 20/3 | 1.625 | 0.033 | 1.08 | 2.08 | 1.08 | 1.81 |
| Setting 5 | 10 → 20/3 | 1.743 | 0.030 | 1.10 | 1.59 | 1.10 | 1.50 |
| Setting 6 | 10 → 20/3 | 1.658 | 0.029 | 1.00 | 2.26 | 1.01 | 2.00 |
| Setting 7 | 10 → 20/3 | 1.905 | 0.025 | 1.19 | 1.56 | 1.20 | 1.55 |
| Setting 8 | 10 → 20/3 | 2.091 | 0.024 | 1.14 | 1.83 | 1.15 | 1.64 |

The two comparisons for each baseline print use the same geometry. Each stress setting has one comparison. The smaller of two mesh differences need not bound the remaining error, and an apparent agreement in total brightness can hide a larger relative change in the deletion signal.

A cell of a confusion matrix counts decisions, with true classes in rows and predicted classes in columns. Each class gets 8,192 trials. The nine positions are equally weighted, and the nominal chance level is 11.11%. The maximum conditional standard error of a fraction over 73,728 independent exposures at fixed means is about 0.18 percentage points. Multiple rules use the same exposures. A second grid resolves the **same** specimen more finely. Eight different settings are still eight settings, however many decisions we simulate. We give the range as well as the mean and make no estimate of factory yield from it.

### What if nothing is missing?

The nine-way rule **has to pick a position**, even on an intact panel. To separate detection from localization, we added an intact option in a [supplemental test](results/wafer/intact.md). The input still specifies the pattern, local site and only permitted edit. We reuse the same simulated powers, six windows, one-billion-photon total and sensor settings. This test uses summed readings only.

Two earlier controls in `camera.csv`, `plane-with-clean` and `beam-with-clean`, also include an intact answer. They take the highest of ten scores, with matched predictions and no target false alarm rate. For example, `beam-with-clean` with the selected sums at one billion photons reports a deletion in 709 of 8,192 intact trials. The new study adds a calibrated margin, illumination uncertainty, reference images and changed test conditions. These differences matter when comparing rates.

An alarm requires evidence for a deletion over an intact panel. For each candidate $r$ compute a gain $G_r$ relative to the predicted intact signal, then compare $\max_r G_r$ with one threshold. Below or at the threshold answer “intact.” Above it return the location with the highest score.

* **One view.** Subtract the intact shifted Poisson log score from the candidate's score, using the read variance for the 25 summed sites in each window.
* **A pair.** Let $d_i$ be the measured after-minus-before difference, $c_{ri}$ the change predicted by the smooth bank and $v_i$ the nominal variance of the difference in window $i$. The gain is half the decrease in weighted squared distance.

$$
G_r=\frac12\sum_i\frac{d_i^2-(d_i-c_{ri})^2}{v_i}.
$$

For each prediction grid and window layout, generate 65,536 calibration decisions with no fault under the smooth prediction model. Keep the 0.5% common illumination variation in every exposure. Use one threshold for a single view and another for **all three** reference types. Sort the maximum gains from low to high. Use the value at rank 64,882, counting from 1. This targets a **1% false alarm rate** on nominal intact observations. It already accounts for selecting the strongest of nine possible edits. Freeze these thresholds before evaluating the changed settings.

Here are the results for the six selected windows on the 10 nm grid. The first two rows use fresh nominal control draws. The next four give the mean rates over eight changed settings.

| Exposure | False alarm | Missed | Wrong position | Correct position |
| --- | ---: | ---: | ---: | ---: |
| Control, one view | 0.93% | 16.49% | 40.35% | 43.16% |
| Control, same panel | 0.96% | 69.99% | 19.69% | 10.33% |
| One view | 36.42% | 54.77% | 36.51% | 8.73% |
| Same panel | 1.12% | 66.45% | 22.57% | 10.99% |
| Beam displaced | 1.28% | 66.36% | 22.73% | 10.91% |
| Different print | 14.62% | 47.62% | 39.44% | 12.93% |

The one-view false alarm rate ranges from 0.00% to 100.00% across the eight settings. With an earlier image of the same panel the range is 0.70% to 1.44%.

The one-view alarm rate varies sharply across settings. Here are the **numbers of false alarms among 73,728 clean trials** per setting, using predictions on the same mesh as the test. Repeated trials at a fixed setting vary the noise and illumination. They do not resample the printed edges. A zero count in a setting does not establish that its true alarm probability is zero.

| Setting | 10 nm, one view | 10 nm, same panel | Finer, one view | Finer, same panel |
| --- | ---: | ---: | ---: | ---: |
| 1 | 0 | 1,055 | 0 | 1,136 |
| 2 | 52 | 720 | 1,383 | 715 |
| 3 | 73,728 | 513 | 73,728 | 491 |
| 4 | 0 | 950 | 0 | 964 |
| 5 | 0 | 1,060 | 0 | 1,069 |
| 6 | 0 | 878 | 0 | 876 |
| 7 | 73,186 | 736 | 73,720 | 689 |
| 8 | 67,829 | 686 | 73,568 | 692 |

Keep the original thresholds and predictions, but use the finer grid for the test powers. The corresponding mean false alarm rates are 29.46% for one exposure and 1.17% for two on the same panel. Recompute both the predictions and nominal thresholds on the finer grid. These rates become 37.71% and 1.12%. The deletion miss rates in the latter comparison are 50.06% and 65.77%.

For comparison, the four original directions with the 36° pair have mean false alarm rates of 42.14% for one exposure and 1.04% for the same-panel pair on the 10 nm grid. The [full results](results/wafer/intact.json) retain the individual counts for both layouts, both meshes and every reference choice.

Each table row separates two populations. The false alarm denominator is 73,728 intact decisions per setting. Missed deletions, wrong positions and correct positions partition another 73,728 decisions, divided evenly among the nine known positions. Underlying rates sum to 100% in the last three columns. Displayed values are rounded. The test makes no assumption about the ratio of intact to damaged devices in a production line.

[The replay](src/wafer_intact.py) uses disjoint calibration and test draws. It reuses the primary transfer trials for deletions, including their exposure noise. [The check](tests/wafer_intact_checks.py) restores all 192 original nine-by-nine tables exactly by putting each withheld choice back at the position with the largest score. This isolates the cost of thresholding without adding random differences between the two tests.

### Would a different alarm threshold help?

We chose this **exploratory check** after inspecting the 10 nm false alarms and before scoring the finer grid. The original 1% test and its [design note](results/wafer/intact.md) remain unchanged.

Use the same clean calibration draws and the same noisy test images as above. Repeat all 200 tests with the original predictions and image processing, including the nominal controls, both layouts and all reference choices. Our main comparison here is between one image and a pair from the same panel, using predictions on the test grid.

* **Move the cutoff.** Target 0.1%, 1%, 5% or 10% under nominal conditions. For a target fraction $p$, take the calibration value at ascending rank $\lceil(1-p)\,65537\rceil$. Keep every cutoff fixed across the changed settings. Record the same four outcome counts as above.
* **Remove the cutoff from the comparison.** Within one setting, take a randomly chosen deletion trial and a randomly chosen clean trial. How often does the deletion give the higher maximum gain? Compare all $73{,}728^2$ such pairs, giving ties half credit. This is the empirical area under the receiver operating characteristic curve (AUC). It tests ordering, even if the strongest candidate names the wrong position. A common shift to both populations leaves this ordering unchanged and can still spoil a fixed threshold. The pairs reuse observations and are not independent trials.

* **Change the pairing.** Compare each deletion setting with each *different* clean setting. Keep the same rule, windows and grids. Average the same-setting scores over eight settings and the different-setting scores over 56 ordered pairs. Pooling observations first would instead give one eighth weight to the former group and seven eighths to the latter. We added this comparison after seeing the high same-setting AUC on the 10 nm grid.

Here are mean rates over eight changed settings on the 10 nm grid for the search windows. The pair uses a reference from the same panel. The false alarm and miss columns refer to separate populations.

| Nominal target | One, false alarms | One, misses | Pair, false alarms | Pair, misses |
| --- | ---: | ---: | ---: | ---: |
| 0.1% | 33.10% | 57.04% | 0.11% | 86.28% |
| 1% | 36.42% | 54.77% | 1.12% | 66.45% |
| 5% | 37.34% | 52.35% | 5.19% | 43.16% |
| 10% | 37.50% | 50.97% | 10.29% | 30.55% |

**Setting 3 defeats all four one-view cutoffs.** The highest cutoff is 8.24. The lowest score from an intact panel there is 24.15. The highest score among all deletion trials in settings 1, 4, 5 and 6 is just 15.63. A cutoff low enough to catch even one of those deletions must flag every intact trial in setting 3. See the distributions on [page 42](output/pdf/diffraction-twins.pdf#page=42). [Move the cutoff](https://diffraction.academiccomeback.com/#cutoff) to 15. The rule detects exactly one deletion in setting 6 and flags all 73,728 intact trials in setting 3.

The table gives the percentage of comparisons won by the deletion, including half credit for ties. The terms *same* and *different* refer to the settings of the two trials we compare. Both exposures within a paired trial still use one panel.

| Grid in nm | Six windows | One, same | One, different | Pair, same | Pair, different |
| ---: | --- | ---: | ---: | ---: | ---: |
| 10 | Search | 97.60% | 56.13% | 89.25% | 89.20% |
| 10 | With 36° pair | 89.31% | 59.60% | 93.74% | 93.70% |
| 20/3 | Search | 97.64% | 56.11% | 89.47% | 89.41% |
| 20/3 | With 36° pair | 90.09% | 59.74% | 93.90% | 93.85% |

For the search windows on the 10 nm grid the one-view score wins 97.60% within a setting and 56.13% across different settings. The same-panel rule gives 89.25% and 89.20%. Differencing removes a stable offset in expectation. It also spends half the light on the first image and carries noise from both exposures into the decision.

The [records](results/wafer/thresholds.json) retain all 800 cutoff results. A [separate calculation](tests/wafer_order.py) reuses the simulated observations and checks the table by pooling two score arrays and summing ranks. It evaluates the one-image gain with a logarithm of one plus a fractional change. For the paired gain it subtracts two full squared distances.

## The same footprint for light and current

**Measured inputs.** [Minenkov et al., Table 1 and methods](https://pmc.ncbi.nlm.nih.gov/articles/PMC10895603/) report a mean 88 ± 1 nm film of indium tin oxide (ITO) and 1,009 ± 1 nm thermal oxide on silicon. The reported four-wire resistivity for the wafer group is $(2.3\pm0.4)\times10^{-4}\ \Omega\,\mathrm{cm}$, or $(2.3\pm0.4)\times10^{-6}\ \Omega\,\mathrm m$. This is a bulk-equivalent value derived using the measured thickness. Dividing the central value by 88 nm gives 26.13636 ohms per square. A raw four-terminal resistance measured in one test geometry cannot be used as a sheet value without its geometry factor. The two quoted spreads are correlated through the thickness.

**Optical data credit.** M. Schiek, S. Hollweger, A. Hertwig, E. Ermilova, M. Weise and O. Erdene-Ochir, [*Complex Refractive Index of Indium Tin Oxide Thin Films obtained by Variable Angle Spectroscopic Ellipsometry*](https://doi.org/10.5281/zenodo.10790102), Zenodo v1, 6 March 2024. The data are licensed under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/). We extracted the two rows bracketing 632.8 nm from [NK graded ITO layer.txt](https://zenodo.org/records/10790102/files/NK%20graded%20ITO%20layer.txt?download=1). The source file has SHA-256 `334a2e7141429eee033d0c4d1bd04227cc73879e4e776ea0935104180cc787b6`. Our changes are the wavelength and depth interpolations. The masks, contacts and calculated responses are ours.

| Wavelength (nm) | Top n | Top k | Bottom n | Bottom k |
| ---: | ---: | ---: | ---: | ---: |
| 631.36737 | 1.84054 | 0.01204 | 1.65329 | 0.02688 |
| 632.96338 | 1.83934 | 0.01214 | 1.65097 | 0.02712 |

**Optical calculation.** Interpolate the two complex indices linearly in wavelength. Interpolate again between the two faces at the centers of 11 equal slices. The original ellipsometry fit used a graded Drude contribution and surface roughness. We approximate it by the published endpoints, omitting the effective surface layer. The thermal oxide and silicon indices are independent assumptions. The nominal wafer indices need calibration for an actual sample. We compare the alternative index tables separately and together at $h=9,13$.

We evaluate A and B, the two square biases of ±2 nm, rounding alone and a rough contour using the first seed on **one period**. Both Fourier rules are run at $h=7,9,11,13$. For the sharp and grown drawings we also use $h=15$. At $h=9$ we repeat the sharp case with 1, 5 and 21 layers, with permittivity interpolation, and with one-nanometer changes of each film thickness. At every cutoff the eigenproblem includes evanescent modes even when only nine reflected orders carry power in air.

For the absorbing ITO, $1-R-T$ is a residual. $T$ denotes power flowing into silicon at its upper boundary. An independent [field propagation and dissipation integral](tests/wafer_ito_transfer.py) uses matrix exponentials for the tangential fields and integrates the loss inside the patterned layer. It checks both polarizations, both rules, both motifs and four geometry/cutoff combinations in [dissipation.csv](results/wafer/dissipation.csv). It shares the lateral basis with the eigenmode method, so it tests implementation at fixed cutoff. Flat stacks, rectangle projections, a one-dimensional wall and energy accounting check other parts of the calculation.

For the comparison below, each power is the mean over two orthogonal inputs in order $(0,1)$, expressed in parts per million of incident power. We include all five lateral contours at their highest tested cutoffs.

| Footprint | Cutoff | A direct | B direct | A inverse | B inverse |
| --- | ---: | ---: | ---: | ---: | ---: |
| Original | 15 | 1,062.9 | 2,071.5 | 1,079.2 | 1,903.2 |
| Grown 2 nm | 15 | 1,072.7 | 2,214.3 | 1,073.1 | 2,056.4 |
| Eroded 2 nm | 13 | 1,047.5 | 1,925.0 | 1,081.9 | 1,764.6 |
| Rounded | 13 | 1,057.6 | 2,077.1 | 1,088.2 | 1,911.2 |
| One rough print | 13 | 1,019.9 | 2,142.6 | 1,037.5 | 1,978.0 |

B is brighter in all 72 comparisons across geometry, cutoff, optical profile, thickness and substrate variations in [conductor.csv](results/wafer/conductor.csv) and [indices.csv](results/wafer/indices.csv). The smallest difference is 634.8 ppm. These are alternatives applied to two drawings. They do not count as independent manufactured samples.

The calculated size of the contrast depends on the numerical method. For the original drawing B at cutoff 15, the two Fourier rules differ by 168.3 ppm. The largest change across either rule and drawing on raising the cutoff from 13 to 15 is 14.9 ppm. At cutoff 9, replacing the 11 slices by 21 changes an entry by up to 0.399 ppm. Interpolating permittivity changes it by up to 11.52 ppm.

A separate uncertainty comes from the model inputs. Replacing the silicon data at cutoff 13 changes a reading by up to 0.74 ppm. Replacing only the oxide data gives a maximum change of 130.6 ppm. The optical path through a micron of oxide matters even for a small change in its index. Changing the oxide thickness by 1 nm at cutoff 9 shifts a reading by up to 76.1 ppm. Changing the ITO thickness by 1 nm shifts it by up to 6.3 ppm.

For the 32 cases with a second loss calculation, the largest absolute mismatch in absorbed power is 1.260e-14 as a fraction of incident power. That close agreement checks the two implementations at the same spatial truncation. It cannot measure their common truncation error.

### Could a tiny bridge carry current?

At each of the five left and four right terminal sites, put a 20 × 60 nm pad centered vertically, 10 nm in from the outside. In the sheet solve the whole thickness under each left pad is at unit voltage and the right pads are at zero. Each shared pixel edge has conductance $1/R_\square$. Point-only contacts carry no current in this model. Conducting pieces touching one side are equipotential. Floating pieces can be omitted. All current crossing the sample must traverse components touching both sets of pads.

The same 1 nm binary footprint is solved at 1 and 0.5 nm spacing. The maximum relative change among finite resistances is about 0.41%. With the sharp drawings A gives 62.98 Ω and B is open. With 2 nm lateral growth A gives 53.48 Ω and B gives 87.49 Ω. These values neglect interfacial resistance and extend a uniform continuum law to very narrow necks. A film can become granular, damaged or discontinuous at such a neck.

We also changed the input geometry. For seeds 100000 through 100063 we draw one field per seed, use it on both drawings, then shift it by −2, 0 and +2 nm. The displayed seed 1729 is separate. A connects in all 192 cases. The table counts B footprints with a conducting path, out of 64 at each bias.

| Additional check on B | −2 nm | 0 nm | +2 nm |
| --- | ---: | ---: | ---: |
| Original binary sampling | 25 | 54 | 64 |
| Half-pixel shift in x, y or both | 25 | 54 | 64 |
| Erode the printed contour by a further 1 nm | 18 | 51 | 64 |

The [sampling check](tests/wafer_ito_sampling.py) uses bilinear interpolation of the blur minus the threshold before the new binary decision. No shifted sample changes its connection status. Erosion uses a 3 × 3 square on the binary mask and leaves every pad covered. Altering a contour, moving the sampling grid and refining a resistor mesh have different consequences. These changes can act on many cells at once, outside the single-cell edit guarantee in the paper.

### Where does the current enter?

Move the contacts to the top of an 88 nm film and solve $\nabla\cdot(\sigma\nabla V)=0$ with insulating walls, gaps, base and free top surface. An ideal top contact fixes the potential at the surface only. For a finite specific contact resistance $\rho_c$, the normal current density entering the film is $(U-V_{\rm surface})/\rho_c$. The [volume code](src/wafer_volume.py) balances flux through the six faces of each volume. It puts neighboring half-cell resistances in series and adds the interface resistance on a contacted face.

For a graded film the top resistivity is 1.5 times the bottom value, inspired by the grading in the ellipsometry fit. A linear resistivity profile is normalized so that the depth average of **conductivity** matches the measured sheet value. This is a model for the direct-current profile. The optical interpolation does not determine that profile by itself.

The first three levels use maximum spacing 8, 4 and 2 nm with every sidewall and pad edge fitted. On the last level we further divide lateral intervals within 5 nm of boundary lines and the top 12 nm of the film. The interior keeps the 2 nm baseline. A 1 nm level label therefore means local refinement. We use conjugate gradients with an algebraic multigrid preconditioner. We check the linear residual, terminal balance, maximum principle and power dissipated by horizontal flow, vertical flow and contacts.

| Pristine A | Resistance |
| --- | ---: |
| Through-thickness terminals on the sheet, 0.5 nm pixels | 62.98 Ω |
| Uniform film, ideal top contacts, 2 nm level | 85.75 Ω |
| Graded film, ideal top contacts, 2 nm level | 90.45 Ω |
| Uniform film, refined near edges and surface | 85.18 Ω |
| Graded film, refined near edges and surface | 89.79 Ω |
| Graded film, $\rho_c=R_\square(100\,\mathrm{nm})^2$, 2 nm level | 309.90 Ω |

For a comparison on identical grids, we [ran one further control](tests/wafer_pads.py) with uniform material and the same 3,252,000 unknowns as the refined graded calculation. Allowing the resistivity to rise toward the top adds 4.61 Ω on that grid and 4.70 Ω at the 2 nm level. In each comparison we kept the film thickness, sheet resistance, footprint and pad conditions fixed.

In a further sensitivity case we insert $3\times10^{-7}\,\Omega\,\mathrm m^2$, a scale from [Alam et al.](https://doi.org/10.1016/j.tsf.2024.140398) for a **different** ITO and silver interface. Only two pads on each side meet the connected component of pristine A. Each side therefore has area $2.4\times10^{-15}\,\mathrm m^2$. The two interfaces alone contribute about 250 MΩ at this assumed value. This limiting calculation illustrates the risk of extrapolating a macroscopic contact measurement to a nanometer-scale pad.

There are three independent checks on electrical implementation. The [voltage audit](tests/wafer_ito.py) recovers components, terminals and energy from archived maps. The [small circuit check](tests/wafer_ito_circuit.py) solves directly in SI units using weighted edge drops, including explicit surface nodes. Finally a [slab benchmark](tests/wafer_ito_slab.py) uses separation of variables for two adjoining top contacts with positive interface resistance on a rectangular strip. It compares both resistance and the fraction of power lost at the interface. For a linear resistivity profile the modes are expressed in modified Bessel functions. At 1 nm spacing the graded-strip resistance error is 0.0143% in the 100 nm transfer-length test and 0.762% at a sharper transition. The strip is a control geometry. Those errors cannot be assigned to the patterned devices.

### Can a connection be buried?

Take the 88 nm graded film with ideal top contacts. Keep the surface of B exactly as designed but widen the material by 2 nm on each side at the base. In the [stepped model](src/wafer_sidewalls.py), the top slice still has no conducting path. Below the surface a bridge forms. The predicted resistance is **127.70 Ω**. To see where current crosses, integrate its horizontal component through the vertical cut between columns one and two. A point contact carries no current here. The lower 44 nm carry **64.7%** of the net current across that cut.

The [test design](results/wafer/sidewalls.md) specifies five profiles. The code dilates or erodes the union of the filled squares. Each of 16 bands is 5.5 nm thick, and edge offsets are rounded to 0.5 nm at their midpoints. The electrical calculation uses two depth cells per band and fits every boundary with lateral subdivisions of at most 2 nm. The optical calculation uses each of the same 16 lateral shapes, with the contacts removed and the optical index sampled at the middle of the band.

| Profile | Top to base (nm) | R of A (Ω) | R of B (Ω) | B direct (ppm) | B inverse (ppm) |
| --- | ---: | ---: | ---: | ---: | ---: |
| Vertical | 0 to 0 | 90.74 | open | 2,095.0 | 1,889.7 |
| Grown | +2 to +2 | 74.17 | 111.79 | 2,241.8 | 2,044.1 |
| Wider base | 0 to +2 | 77.39 | 127.70 | 2,173.4 | 1,974.1 |
| Lower neck | −2 to +2 | 82.72 | 177.85 | 2,105.4 | 1,905.9 |
| Upper neck | +2 to −2 | 83.55 | 202.26 | 2,085.6 | 1,880.9 |

The powers are for order $(0,1)$ averaged over the two incident polarizations at $h=9$. The current model for every row has ideal top contacts and the original resistivity gradient. Increasing the lateral mesh limit to 4 nm changes the last three B resistances by up to 1.69%. Doubling the depth resolution changes them by up to 0.44%. The change is larger when we also alter the geometry. Using eight bands with 1 nm rounding changes these values by up to 5.68%. Using 32 bands with 0.25 nm rounding changes them by up to 2.26%. Each comparison uses the table as the reference.

Moving the neck up shifts the power by −19.8 ppm with the direct rule and −25.0 ppm with the inverse rule. The corresponding shifts with unrounded wall offsets are −19.6 and −24.8 ppm. For either neck location in the table the two rules themselves differ by at least 199 ppm in **absolute power**. Their shifts agree more closely because much of this discrepancy cancels. At $h=7$ the shifts are −19.5 and −27.3 ppm with the rounded offsets. The direction repeats across all six comparisons. This suggests testing a calibrated difference between two exposures. The spread across rules cannot tell us the true error of such a difference or the sensitivity of a physical detector.

For the wider base on B, raising the cutoff from 9 to 11 gives 2,160.2 and 1,977.0 ppm respectively. The largest effect of omitting the half-nanometer rounding at $h=9$ across all three slopes, two drawings and two rules is 0.58 ppm. These checks compare optical discretizations with contacts absent.

### Which side should carry the bridge?

Keep the volume fixed at 23,763,146 nm³. Compare the last two profiles, called `bottom` and `cap` in the tables. The first recedes by 2 nm at the top and extends by 2 nm at the base. The second reverses the order of the horizontal sections. On B the connection across the cut moves from the lower half to the upper half. The contacts stay on the top surface. In a uniform film the second test is equivalent to contacting the opposite side of the first shape.

For fractional depth $z$ from the top, let the local resistivity be proportional to $r(1-z)+z$. Normalize the mean conductivity at each ratio $r$ to preserve the same sheet resistance. A ratio of 1 gives a uniform film. A ratio of 1.5 gives our original material model with the base more conductive. A ratio of 2/3 reverses that material profile. We compare ideal top contacts and the illustrative 100 nm transfer length from page 45.

| Ratio | Lower neck (Ω) | Upper neck (Ω) | Upper minus lower (Ω) | Lower with interface (Ω) | Upper with interface (Ω) |
| --- | ---: | ---: | ---: | ---: | ---: |
| 2/3 | 198.35 | 167.06 | −31.29 | 384.71 | 352.96 |
| 1 | 186.47 | 183.07 | −3.39 | 372.51 | 369.26 |
| 1.1 | 184.16 | 187.29 | +3.13 | — | — |
| 1.2 | 182.20 | 191.29 | +9.09 | — | — |
| 1.3 | 180.53 | 195.11 | +14.58 | — | — |
| 1.4 | 179.09 | 198.76 | +19.67 | — | — |
| 1.5 | 177.85 | 202.26 | +24.41 | 363.63 | 388.79 |

The first three resistance columns have ideal interfaces. A dash means we did not run that interface case. Differences are computed before rounding. Moving the bridge up saves **3.39 Ω** in a uniform film and costs **24.41 Ω** in the original graded film. The ranking has reversed by a ratio of 1.1 on both the 4 and 2 nm grids. This interval applies only to the conditions of this test.

The rankings at 1 and 1.5 also survive doubling the number of depth cells to 64, with and without the illustrative interface resistance. Relative to the table the largest change over the 12 repeated endpoint and uniform resistances is 0.439%. On the 4 nm lateral grid the corresponding maximum is 1.69%.

Why does the material at the narrow connection matter? In the uniform, ideal-contact runs the lower neck puts **75.5% of the loss below the midplane**. Its mirror puts **88.6% above it**. The route from the top contacts is longer with the lower neck. A more conductive base can still reduce the total loss at a fixed current because it brings the best material to the constriction.

The second calculation of power uses the voltage in each horizontal section. For horizontal faces, the energy loss stays in one section. For vertical faces, divide the squared current times series resistance between the two neighboring half-cells according to their individual resistances. At an ideal pad the loss is assigned to the first half-cell. The summed fractions along all three axes agree with the edge-based solver. [Independent checks](tests/wafer_sidewall.py) also rebuild a small asymmetric circuit directly in SI units, recover the result for vertical walls with the earlier solver, count the occupied area from lattice corners and compare it with the mean optical coefficient.

### Could the order be a grid artifact?

On the graded film, changing from 16 bands rounded to 0.5 nm to eight rounded to 1 nm raises the upper-neck resistance from 202.26 Ω to 213.74 Ω, a 5.7% shift. For comparison, the uniform-film saving in the 16-band model is only 1.8%. To test the difference itself we [repeated the comparison](tests/wafer_wall_study.py) on each pair of mirrored shapes with ideal contacts. Each entry below is the upper-neck resistance minus the lower-neck resistance. The grading has $r=1.5$. We used eight earlier solves and 20 further calculations.

| Wall bands | Rounding (nm) | Lateral limit (nm) | Depth cells | Uniform difference (Ω) | Graded difference (Ω) |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 8 | 1 | 2 | 32 | −3.59 | +28.41 |
| 16 | 0.5 | 2 | 32 | −3.39 | +24.41 |
| 32 | 0.25 | 2 | 32 | −3.31 | +22.85 |
| 8 | None | 2 | 32 | −3.21 | +21.36 |
| 16 | None | 2 | 32 | −3.23 | +21.59 |
| 32 | None | 2 | 64 | −3.23 | +21.57 |
| 32 | None | 1 | 64 | −3.24 | +21.40 |

The differences have opposite signs in every row. The last row uses 20,493,760 unknown voltages for each shape. The uniform results are 178.33 Ω with the neck below and 175.10 Ω above. The corresponding graded values are 171.06 and 192.46 Ω. The largest relative error in the flux and power balance across the 20 new runs is 2.77e-9.

Rounding affects the shape. Changing the depth or lateral subdivision at fixed bands changes the numerical solution on that shape. Even without rounding, each band still has vertical sides. The smallest coordinates are mathematical subdivisions of a step, without a claim of atomic-scale accuracy.

All these estimates assume that conducting material is continuous even in a nanometer-wide constriction. A laboratory study would have to test that assumption directly. **An open circuit means zero current in the specified network.** Gaps are insulating by construction. The solver assigns no tunneling current to a gap and uses the same local conductivity law inside a narrow neck as elsewhere at that depth. The unit voltage fixes a scale in a linear direct-current calculation. We do not model a particular operating voltage, field-dependent conductivity or heat flow. The depth plots show where the electrical power is dissipated. They cannot tell us which part of the device gets hottest.

## What a laboratory test would need

Measure the substrate and overlayer on the same wafer. Determine the sidewall profile, film continuity, edge correlation and the smallest surviving necks by independent metrology. Characterize pads and contact resistivity at relevant dimensions. Use blank, dark and flat-field exposures to characterize the pupil, illumination, stop leakage and sensor noise. Give the decoder only quantities available during use, freeze it on calibration specimens and test on independent specimens with an unrevealed answer key. Include intact panels, other sites and missing or extra material outside the library. Report false alarms, missed faults and wrong locations separately.

The simulation asks how assumed physical effects change a precisely specified ambiguity. It does not demonstrate an inspection instrument, a process tolerance, a transistor or a way to infer electrical continuity from one optical power. The raw intensities, fields, contacts and decision records let a reader test a narrower interpretation directly.

## Replay

Run in the repository root. The first command uses the Python standard library and does not solve any fields. It checks coverage, exported geometry, powers, units, the worked example, component labels, numerical diagnostics and confusion matrices.

```sh
python -B tests/wafer_records.py
```

For the CPU replay, use the following packages in a fresh Python 3.12 environment. It reads the archived powers and independently regenerates the randomized decisions, with integer counters and confusion matrices required to agree. It checks the numerical convolution of the camera noise distributions, runs controls on the ITO film, corner contacts and graded slab, and repeats the 3,252,000-cell uniform contact calculation. Allow several GiB of memory. It does not require an OpenCL device.

```sh
python -m pip install numpy==1.26.4 scipy==1.15.3 grcwa==0.1.2 autograd==1.8.0 pyamg==5.4.1
python -m pip check
python -B reproduce.py wafer -j 1
```

**Why SciPy 1.15.3?** The original Windows run used NumPy 1.26.4 and SciPy 1.13.1 with PyAMG 5.4.1 loaded separately. That combination falls outside the solver package's declared support. PyAMG 5.4.1 requires at least SciPy 1.15.0. The commands above use a compatible set of wheels.

We installed the packages above in a fresh Windows environment with OpenBLAS. The default replay reproduced every integer count and confusion matrix across 96 ideal-aperture rows, 1,472 camera rows, 1,952 transfer and matched rows and 24 noise diagnostics. It also matched all 200 intact tests, the cutoff counts and the ordering comparisons. The random trials used the original input powers.

We separately repeated the CPU wave and transport solves. Across 936 polarized rows (10,736 powers) the largest absolute change was $1.04\times 10^{-12}$ as a fraction of incident power. Across 163 finite resistance records the largest relative change was $5.37\times 10^{-14}$, and the same nine records remained open. These counts include repeated controls. We used one BLAS thread per process, with the Haswell target selected for the main Fourier solves on an AVX2 processor. The [replay script](tests/wafer_replay.py) reports both maxima after checking the individual models.

The full solve is much more expensive. It additionally needs a working vendor OpenCL runtime and [PyOpenCL](https://documen.tician.de/pyopencl/). To list the devices in the order used by the driver and rerun the calculations, use

```sh
python -m pip install pyopencl==2026.1.5
python -m pip check
python -c "import pyopencl as cl; print([d.name for p in cl.get_platforms() for d in p.get_devices()])"
python -B reproduce.py wafer --solve --device 0 -j 1
```

The original OpenCL installation used `platformdirs` 3.10.0, below the 4.6 minimum declared by PyOpenCL 2026.1.5. We checked the installation above with `platformdirs` 4.15.0, `pytools` 2026.1.1, `siphash24` 1.9 and `typing_extensions` 4.11.0. It recognized all three devices.

Choose the zero-based device index with enough memory for the largest panel. The 4 nm grid needs about 20 GiB in OpenCL buffers and a single allocation larger than 2 GiB. The largest follow-up electrical grid has 20,493,760 active voltage unknowns, so the full study also needs ample host memory. The program checks the device limits with an additional safety margin. The reference machine used an AMD Radeon Pro W7900 for the largest grids and Intel Arc B580 and UHD 770 devices for smaller jobs. Plan for tens of GiB of temporary field maps and many hours to days of computation. The whole replay can run sequentially on one sufficiently large device. It does not require the original hardware. Different floating-point libraries, compilers and devices can change low-order digits.

For the nominal $20/3$ nm step, the shell passed `6.66666666666667` to the first periodic and focused runs. The other groups used the direct result of `20/3`. The replay preserves both input values. They differ by less than $4\times10^{-15}$ nm and yield the same grid dimensions.

The default replay directory is `build/wafer-rerun`. Use an empty directory for a fresh solve. The runners can resume compatible cached fields. Keep separate work directories for changes to model definitions. Run a single stage if needed.

```sh
python -B src/wafer_suite.py --stage waves -j 1
python -B src/wafer_suite.py --stage contacts
python -B src/wafer_suite.py --stage maxwell --device 0
python -B src/wafer_suite.py --stage counts
```

`waves` computes both Fourier rules, material substitutions and integrated dissipation. `contacts` regenerates the sheets, edge fields, three-dimensional contact calculations and the joint optical and electrical sidewall study, including the additional wall comparisons. `maxwell` generates the time-domain fields and projects the camera. `counts` uses the published powers by default. To score new powers after all stages, pass `--data build/wafer-rerun/tables` and a separate `--output` directory to the counts stage. A fresh noise draw seeded identically can diverge after a tiny change in its Poisson mean, so we test counters on the same input powers and compare new field solves numerically.

[wafer_replay.py](tests/wafer_replay.py) checks the two dielectric Fourier tables to absolute tolerance $10^{-8}$ in power. The target relative tolerance for the OpenCL fields reduced to observables is $5\times10^{-5}$, with absolute tolerances $2\times10^{-8}$ for periodic outputs, $10^{-10}$ for finite panels and $5\times10^{-12}$ for red-site fractions. The [ITO checks](tests/wafer_ito.py) and the [independent loss check](tests/wafer_dissipation.py) define separate tolerances. These are rerun thresholds, independent of how far a chosen mesh or an assumed material might be from an actual device.

### Do the graphics processors agree?

A comparison can be sensitive to the processor when the quantities of interest are small differences between large signals. To isolate this effect we repeated ten settings from scratch with each of three OpenCL devices. Each processor sees the same clean pattern, the same nine possible deletions and both input polarizations with the focused beam on a 10 nm grid.

For each exposure, compare the nine windows with 25 red sites per window. This gives 4,500 site fractions per device. Also average the two polarizations, sum the 25 sites in each window and subtract the corresponding clean measurement. This gives 81 signed changes per device. We report the norm of the difference between the two change vectors divided by the norm of the first. Each run is checked against the original powers, including the reference subtractions used here.

| Devices compared | Largest site difference | Relative difference of change vectors | Largest change discrepancy |
| --- | ---: | ---: | ---: |
| W7900 and Arc B580 | 1.522e-14 | 1.265e-7 | 2.382e-13 |
| W7900 and UHD 770 | 1.522e-14 | 1.265e-7 | 2.382e-13 |
| Arc B580 and UHD 770 | 0.000e+0 | 0.000e+0 | 0.000e+0 |

The OpenCL device label `gfx1100` corresponds here to the Radeon Pro W7900. The machine reported driver 32.0.21045.3001 for that device, 32.0.101.8864 for the Arc B580 and 32.0.101.7085 for the UHD 770. The first and last numerical columns give absolute differences as fractions of incident beam power. The middle column is dimensionless. The devices run the same code. Small variations in floating-point arithmetic can survive subtraction.

We also repeated all ten exposures on the **same UHD 770** in the fresh Python environment above. The largest change over 4,500 site fractions was $1.271\times 10^{-14}$ or less. The relative change in the vector of 81 differences was $9.02\times 10^{-8}$. This extra run is a software check and is excluded from the three-device table.

Where did the small change enter? Each run saved the complex field arrays before the camera projection. Across the 20 arrays (ten cases, two polarizations) their relative difference in Euclidean norm was $6.56\times 10^{-8}$. We processed each set of arrays through both installations of [the camera code](src/wafer_pixels.py). With the field arrays fixed, no site fraction moved by more than $4.24\times 10^{-21}$. Nearly all the observed change was already present in the fields. Several software components changed together, so this comparison cannot identify a single package as the cause.

These repeats test numerical portability at a fixed discretization. A shared error in the physical model or the implementation can survive that comparison. Use [wafer_devices.py](src/wafer_devices.py) to repeat this subset on a machine with one or more suitable devices. For example, to compare a run on the first local device with the recorded powers, use

```sh
python -B src/wafer_devices.py solve --device 0
python -B src/wafer_devices.py compare --device 0
```

Pass the same list of device indices to both commands for pairwise comparisons. The reference archive contains all three runs in `devices.json`. These repeated settings do not add to the count of 402 distinct time-domain settings.

## Data directory

[results/wafer](results/wafer) contains the records behind the paper and the interactive experiment.

| Files | How to read them |
| --- | --- |
| `wafer.csv`, `wafer_li.csv` | 248 polarized records per Fourier rule. Labels 0 and 109 denote A and B. Orders R1 through R8 are $(1,0),(0,1),(1,1),(1,-1),(-1,0),(0,-1),(-1,-1),(-1,1)$. All entries are fractions of incident power. |
| `devices.json` | Three independent runs on different devices, each containing the complete ten-case focused-beam subset at 10 nm. Device comparisons use the order in `runs`. |
| `periodic.json`, `panels.json` | Time-domain cases at the indicated grid spacing. The two output blocks are incident x and y. Each block retains multiple time windows. `hole0` to `hole8` correspond to copies 1 to 9. The extra `addB` and `dropB` cases form a different two-class test. |
| `pixels.json`, `challenge.json`, `refine.json` | Separate polarizations and site fractions. The main bank has 83 camera cases. The two follow-up banks each have 116. Eight of the field solves in the first follow-up also serve as resolution checks in the main panel bank. Overall there are 402 distinct time-domain settings including controls. |
| `controls.json`, `fields.bin`, `edges.json`, `pupil.bin` | Diagnostics and illustrations. The fields use little-endian float32 real and imaginary pairs in two successive 300 × 300 arrays of complex $E_x$, silica then nitride. Crops are binary packbits in row order. The unblocked pupil density is a 730 × 730 array of little-endian float32 values, two samples per axis per physical pixel. |
| `one.json`, `trace.json`, `ablation.csv` | Worked center deletion, pairwise template distances and 24 noise diagnostics. |
| `likelihood.json` | Each of 18 checks includes the direct convolution confusion matrix and paired changes in decisions. The three counts are wrong to right, right to wrong, and one wrong answer to another. Rows have the same order as in `camera.csv` within each matrix. |
| `panel.csv`, `camera.csv` | 96 ideal-aperture and 1,472 sensor rows. `photons` is per image. `incident_total` includes the earlier image. `accuracy` is a fraction. `worst_correct` is the smallest diagonal entry, measured in decisions. |
| `intact.json` | Eight calibration thresholds and 200 ten-by-ten matrices. In `matrix` the first row and column mean intact. The nine-by-nine array `withheld` records the best location for each deletion trial that fell below or at threshold. Keys give test mesh, specimen, reference strategy, prediction mesh and windows. |
| `thresholds.json` | Follow-up over the same 200 tests. Keys inside `counts` and each calibration are target false alarms per thousand. `pairs` counts clean versus deletion comparisons within one test. `wins` and `ties` count strictly higher and equal maximum gains for the deletion, respectively. `other` repeats this comparison against each of the other seven clean settings. `intact` and `deleted` give the minimum, empirical 5th, 50th and 95th percentiles, and maximum gains. For each percentile round the rank up. The 10 nm single-view stress tests with the search windows include `tails`, the number of trials strictly above each integer score from −90 through 130. |
| `challenge.csv`, `refine.csv` | 704 and 1,248 transfer and matched rows with per-setting confusion matrices and two total doses. |
| `conductor.csv`, `indices.csv`, `graded.json`, `dissipation.csv` | 240 polarized film results plus 48 alternate-substrate rows, planar and projection checks, and 32 independent transfer comparisons. R0 is specular power. |
| `sheet.json`, `voltage.json`, `contacts.csv` | 20 sheet solves, ten 940 × 640 cropped potential maps and 195 paired contour rows. Decode the `voltage` field from Base64, decompress with zlib and read little-endian float32 in row order. −1 is a gap and −2 is an electrically floating island. |
| `uniform.json` | Additional uniform control on the refined grid of pristine A. The solution and voltage section use the same units as `volume.csv` and `spread.json`. |
| `volume.csv`, `spread.json` | 39 volume solves, including the three locally refined cases. The vertical section uses cell boundary arrays `x` and `z` and a cell-centered voltage array. |
| `sidewall_electrical.json`, `sidewall_light.json` | 39 transport records and 60 optical cases with two polarizations each. `cut` gives net flow across the cut by depth, as fractions of terminal current. The optical rows contain orders R1 through R8, R0, total reflection, transmission into silicon and absorption. |
| `sidewall_grade.json`, `sidewall_power.json` | 46 additional profile and interface controls and eight repeated cases with dissipated power by depth. `grade` equals the resistivity ratio minus one. Each row of `depth_fraction` gives fractions of total dissipated power along z, y and x, in that order. |
| `sidewall_refinement.json` | Twenty further electrical runs. Four fill in uniform controls on the rounded walls. Sixteen use the exact midpoint offsets with no rounding. Combine these runs with eight of the original entries as specified in [the plan](results/wafer/sidewalls.md). |

[planes.json](results/wafer/planes.json) contains 60 additional cuts from the same volume solves. For each of 15 geometry and contact settings, `top`, `middle` and `base` are sampled at the midpoints of the cells containing depths 0.5, 44.5 and 87.5 nm. `depth_nm` records the respective cell centers. `xz` follows a section at $y=150.5$ nm in the first row of the period. Each field is Base64-encoded, zlib-compressed little-endian uint16 in row order. The horizontal shape is 940 × 640 from $(280,80)$ nm. The vertical shape is 88 × 640 starting at $x=280$ nm. Codes 0 and 1 mark a gap and an unconnected island. For other codes $v$, potential is $(v-2)/65533$. The experiment maps it to 254 display levels, without averaging across material boundaries.

For a compact route through the evidence, start with the [worked exposure](results/wafer/one.json), then compare [the same windows under noise](results/wafer/ablation.csv) and [under a changed specimen](results/wafer/challenge.csv). For the electrical result, compare [the lateral sheet](results/wafer/sheet.json) to [the top-contact calculations](results/wafer/volume.csv).
