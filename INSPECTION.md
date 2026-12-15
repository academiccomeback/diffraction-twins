# Finding one fault by diffraction

A controlled example for testing optical inspection algorithms. The two possible masks have **identical ideal intensities everywhere**. One passes current and one does not. Every single toggle preserves that distinction. Can a detector identify both the original pattern and the site of a change?

[Paper, pages 27–31](output/pdf/diffraction-twins.pdf#page=27) · [Download the offline experiment](https://github.com/academiccomeback/diffraction-twins/releases/download/v2.0.0/experiment.html) · [Formal statements](lean/Statements.lean) · [Trial records](results/coupon/)

Open **Inspection** in the experiment. Select a cell, move the fault to another copy, then switch the detector. The upper readout uses the ideal or expected powers for your particular choice. The lower chart shows saved results averaged over **all** possible changes. Each noisy condition has 2,048 trials per input. The two clean inputs are scored separately.

| Specimen | What changes | What counts as a correct answer |
| --- | --- | --- |
| One isolated motif | Any one of 54 sites in one of two designs | Source and site, or clean |
| Nine copies of the same motif | One fault in the whole finite array | Source, site and copy, or clean |
| Periodic relief grating | The same fault in **every** period | Source and site, or clean |

The first two experiments use a coherent, scalar thin screen. The third changes the forward model and the boundary conditions. It tests whether the pristine equality survives a wave calculation with depth. No physical device was measured.

## The copy problem

Nine identical copies start at $(12i,12j)$ in units of the cell pitch, for $i,j$ from zero through two. At any reciprocal order $(u,v)/12$ the position of the copy multiplies the field of the edit by

$$
  e^{2\pi\mathrm{i}(ui+vj)}=1.
$$

This is an exact loss of information. Even a detector that could read the **complex field** at every such order could not tell these nine copies apart. With equally likely copies the best possible average copy score is one in nine. More photons at those same orders cannot fix this.

**Try it.** Choose *Nine copies*, *Copy tie*. The missing square is $(2,2)$ in mask A. Move it across the top row of copies. All four readings stay fixed. Choose *Six spots* and move it again.

| Copy | Horizontal order | Vertical order | Diagonal + | Diagonal − | Horizontal 1/10 | Vertical 1/10 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| (0, 0) | 298.8146 | 87.7454 | 64.2829 | 55.6742 | 55.8215 | 10.9881 |
| (1, 0) | 298.8146 | 87.7454 | 64.2829 | 55.6742 | 54.2842 | 10.9881 |
| (2, 0) | 298.8146 | 87.7454 | 64.2829 | 55.6742 | 54.9542 | 10.9881 |

These are reduced powers divided by $9^2$. The last two detectors sit at $(1/10,0)$ and $(0,1/10)$. A shift of 12 cells advances one of their phases by 1.2 turns, leaving a 72° rotation. The intensity changes because the edited square interferes with the rest of the panel. A rotation alone would not guarantee distinct intensities. [The tenth-root calculation](lean/Statements.lean) checks that all three positions on either axis give distinct cross terms for every possible local edit of either design.

With four orders and these two extra spots, **all 973 answers** have different signatures. The smallest maximum-coordinate distance between any two is exactly $(\sqrt 3-1)/9$. Removing $(2,2)$ or $(3,2)$ of A in copy $(1,0)$ attains it. If each normalized reading is wrong by strictly less than half this number, the nearest signature is unique. At the midpoint, the two answers tie.

### One reading can suffice and still perform poorly

Theorem 14 gives a single resolving direction arbitrarily near the origin for any finite rectangular panel of this type. One concrete choice on the nine-copy array is $(t,71t)$, with $t=25\arccos(1/16)/(2\pi)-6$. [The integer calculation](src/panel.py) puts all 973 powers over a common denominator. Its closest pair is labels 522 and 747. In copy $(2,2)$ of B, fill $(3,0)$ or remove $(4,4)$. Use *Close pair 1* and *Close pair 2* to compare them.

For ten million expected counts on the clean panel the two means are about 9,804,445 and 9,804,443. Their difference is just 2.42 counts. Each Poisson standard deviation is about 3,131 counts. This particular angle separates every answer exactly, yet the two distributions nearly coincide. Other single angles may behave differently.

Suppose these two faults are the only choices and equally likely. Compare their Poisson probabilities at the observed count. In this example the rule chooses the higher-mean input at 9,804,444 counts and above. Its calculated success rate is **50.015%**. This is a two-input numerical calculation, separate from the 973-answer trials below. [The calculation](tests/inspection_tables.py) sums probabilities by recurrence around each mode, truncating about 14 standard deviations out. The result is approximate.

| Layout at this clean count | Source and site | Source, site and copy | False alarms on 4,096 clean trials |
| --- | ---: | ---: | ---: |
| One tilted point | 13.31% | 5.98% | 3,942 |
| Four orders | 95.71% | 10.63% | 0 |
| Six spots | 96.77% | 90.24% | 0 |

Each row uses 1,990,656 edited trials. The four-order decoder chooses the first copy in a tie. Six spots still miss many instances of particular faults. For example, adding $(3,8)$ of A in the central copy succeeded in just 932 of 2,048 trials. Zero observed false alarms does not imply zero risk. [All counts, including the weakest label at each setting](results/coupon/panel.json)

## One isolated motif

The 108 edits and the shared clean answer give 109 labels. For the 144 directions $(u,v)/12$ with $0\le u,v<12$, the best possible two-spot gap in maximum norm is $9-5\sqrt3$. No single grid point works. The two axial spots attain that bound. Adding the two diagonals increases the gap to $\sqrt3-1$. [Result 12 and Result 13](output/pdf/diffraction-twins.pdf#page=27) include a separate example of one freely placed spot off the grid. No global optimality over continuous angles is claimed.

**Try it.** In *One motif*, compare *Remove X* with *Remove Z*. One axial reading is identical and the other changes by just 0.339746. The extra diagonal provides a much larger difference for this pair. A different pair, X and Y, now limits the worst-case gap.

A pitch of 100 nm sets the length scale. For each exposed unit edge, independently displace the central 80% along its normal. The displacement has a centered Gaussian distribution before clipping to ±9 nm. The fixed ends prevent the signed strips from overlapping. Integrate each strip as a rectangle and add its field before taking the squared modulus. The reference library always uses straight edges.

| Edge spread before clipping | One free spot | Two axes | Four spots | Four spots, likelihood rule |
| --- | ---: | ---: | ---: | ---: |
| 0 nm | 68.93% | 91.17% | 99.74% | 99.98% |
| 0.5 nm | 31.53% | 75.24% | 97.87% | 99.00% |
| 1 nm | 18.51% | 59.35% | 92.30% | 95.40% |
| 2 nm | 10.55% | 38.92% | 74.35% | 81.20% |

Each rate measures complete recovery in 221,184 edited trials at one million expected counts on the ideal clean mask. The first three columns use maximum distance across coordinates, minimized over the library. The fourth maximizes the Poisson likelihood for a perfect mask. At 1 nm the four-spot maximum-norm score increases from 92.30% to just 92.74% at ten times the count. More light reduces counting fluctuations around a distorted signal. It does not remove the distortion.

### How the photon budgets work

For both scalar experiments, multiply each reduced power by the squared cell form factor and the same gain for all selected channels. The form factor is $\mathrm{sinc}(k_x)\,\mathrm{sinc}(k_y)$ with $\mathrm{sinc}(x)=\sin(\pi x)/(\pi x)$ and value one at zero. Set the gain separately for each layout so the sum of expected **clean detected** counts is fixed. Draw independent Poisson counts for the edited or pristine specimen. Divide back by the known gains and squared factors for nearest-template decoding. The likelihood decoder compares the corresponding unreduced means.

In [scalar.json](results/coupon/scalar.json), `four_equal_count` and `four_ml_equal_count` make this equal-count comparison. The `four` and `four_ml` fields instead keep the illumination used for the two axes and collect extra photons. Values with a null count use the expected signal directly. The perturbations of different edges are independent in this stress test. Actual process variations can be correlated.

## When the clean masks stop matching

To test the thin-screen assumption, place one motif in a 1,200 nm square period. A 100 nm grid defines lossless ridges of index 1.60 on a substrate of index 1.46 under air. The ridge height is 80 nm. Illuminate with 633 nm light at normal incidence. [The wave calculation](src/coupon_wave.py) integrates the permittivity over each occupied square, solves for coupled layer modes, matches tangential fields and averages two orthogonal incident polarizations. Each reflected power sums both outgoing polarizations.

The scalar field is a sum of identical cell responses multiplied by position-dependent phases. In this model the electric field at a ridge depends on the other ridges. Equal pair counts no longer force equal data. At cutoff 21 the clean reflected fractions in order $(0,1)$ are about **400 and 651 parts per million**. At cutoff 9, moving the ridge index from 1.001 to 1.60 moves the B/A ratio from about 1.00062 to 1.674. [Clean sweep](results/coupon/sweep.csv)

**Try it.** Select *Periodic relief* and *Height test*. Suppose the instrument uses an 80 nm library when the actual grating is 79 nm high. With no photon draw, two orders identify 30 of 108 faults. Four orders identify 98. Eight identify all 108. The eight add the opposite orders. In this calculation those opposite readings need not be duplicates.

At cutoff 13 the following fractions of trials recover the correct pattern and edit. The library assumes 80 nm. All rows use ten million expected **incident** photons, 221,184 edited trials per row and layout, and a separate set of 4,096 clean trials.

| Actual height | Two spots | Four spots | Eight spots | False alarms with two spots |
| --- | ---: | ---: | ---: | ---: |
| 79 nm | 30.62% | 87.03% | 99.82% | 2,635 |
| 80 nm | 77.65% | 98.57% | 99.98% | 508 |
| 81 nm | 32.08% | 87.87% | 99.85% | 1,686 |

Four and eight spots had zero observed false alarms in these three settings. The numerical resolution matters too. With no counting noise, using templates at cutoff 13 on 80 nm samples calculated at cutoff 15 gives 91, 107 and 108 correct answers out of 108 for two, four and eight spots. For the two-spot height test at 79 nm, even increasing the incident count to one billion yielded only 27.72% complete recovery. A higher count can make the classifier more consistent about a wrong answer.

The wave-model budget is **incident** photon number in expectation. Each recorded order has a Poisson mean given by that number times its reflected fraction. An observed count in a weak order can be much smaller. At fixed incident flux the extra channels record additional photons. Comparisons with the equal-detected-count scalar experiment must respect that difference.

### Confidence in the calculation

- A cutoff $h$ retains both indices from $-h$ to $h$, giving $(2h+1)^2$ harmonics. Templates use the height and cutoff specified in [vector.json](results/coupon/vector.json). Testing different cutoffs changes the numerical approximation even when the nominal sample is unchanged.
- [A separate implementation](tests/wave_controls.py) propagates tangential fields by a matrix exponential. It shares the finite Fourier basis and material model. It separately constructs the convolution, propagator, boundary match, order indices and fluxes. At cutoffs 3, 5 and 7 for inputs 0, 109, 15 and 21, the largest absolute power difference was below $4\times10^{-14}$.
- Uniform layers agree with the Fresnel formula. Translating a pattern preserves the powers. Transposing it exchanges the channels and incident polarizations. Refining an independent raster input from 96 to 384 pixels per axis reduces the largest power difference from about $5.09\times10^{-6}$ to $3.17\times10^{-7}$. [Control results](results/coupon/wave_controls.json)
- Every reported solve checks total reflected plus transmitted power. Power conservation and agreement at the same truncation cannot bound truncation error. The simulations supply no rigorous error bound or device-level performance guarantee.

This is a candidate benchmark for checking what information an optical measurement could lose on a patterned test structure. [NIST describes grating scatterometry in semiconductor metrology](https://www.nist.gov/programs-projects/optical-grating-scatterometry). [Roberts and coauthors](https://doi.org/10.1364/OPTICA.3.000803) studied finite gratings with defects experimentally. The present geometry, decoder and count model are synthetic. A **single localized defect in a finite relief** needs a different calculation. The [wafer study](WAFER.md) takes up that question, adds finite illumination and collection, then compares predictions with synthetic exposures under correlated edge variation. The periodic solver on this page supplies a separate control.

## Replay and data dictionary

Run in the repository root. The first group uses the Python standard library. The offline experiment tests also need Node.js.

```sh
python -B src/twelfth_certificate.py
python -B tests/panel_records.py
python -B tests/coupon_records.py
python -B tests/inspection_tables.py
node tests/inspect.cjs
```

We used Python 3.12.7, NumPy 1.26.4 and SciPy 1.13.1 for the trial run and full optical replay. Only the electromagnetic controls and wave solves also need grcwa 0.1.2 and autograd 1.8.0. To match that environment, use a separate Python installation for these commands.

```sh
python -m pip install numpy==1.26.4 scipy==1.13.1
python -B reproduce.py coupon -j 1
python -m pip install grcwa==0.1.2 autograd==1.8.0
python -B tests/wave_controls.py
python -B reproduce.py coupon --solve -j 2
```

If you already have the [wafer environment](WAFER.md#replay), keep its SciPy 1.15.3. We repeated the default `coupon` run and `tests/wave_controls.py` there. The finite-panel, scalar and vector counters all agreed, and the electromagnetic controls passed. The complete seven-library wave replay used the versions above.

`coupon` regenerates the finite-panel trials, edge perturbations and vector-wave count trials from archived powers in a separate build directory. The master seed is 20261214, with separate deterministic streams for the conditions. All integer counters must match. `--solve` also reruns the optical controls, clean sweep and all seven libraries. It can take hours. The comparison permits less than $10^{-9}$ absolute error in a power and requires the energy residual below $10^{-8}$. Different numerical libraries may affect the last digits or a near tie. The optical solve uses double precision. [Replay code](tests/coupon_replay.py)

- In [positions.json](results/coupon/positions.json), site $j=x+6y$ has label $1+j$ for A and $55+j$ for B. Coordinates start at zero in the upper left. The clean input is label 0. Coefficients $[a,b]$ denote $a+b\sqrt3$. Oblique numerators use one common denominator.
- In [panel.json](results/coupon/panel.json), a changed label is $1+486b+9j+r$ with $b=0$ for A or $1$ for B and $r=i+3l$ for copy column $i$, row $l$. Zero represents the clean panel. In noisy trials the two pristine sources each get 2,048 draws. `local_correct` counts answers with the right mask and site. `joint_correct` requires the copy too.
- The seven `orders_H_D.csv` files store cutoff H and height D in nm. Each has both incident polarizations for 110 inputs. Clean A and B are 0 and 109. The 108 edits keep the one-motif numbering. `R1` through `R8` follow $(1,0),(0,1),(1,1),(1,-1),(-1,0),(0,-1),(-1,-1),(-1,1)$ in that order. The specular column gives order $(0,0)$ and is excluded from classification.
- In the single-motif and grating trials, `edit_correct` is the number of edits with both source and site recovered. `source_correct` accepts the right source with a wrong site. A pristine guess for a fault is a miss. Either pristine guess on a clean input counts as clean. Exact ties go to the first candidate. `nearest_pair_correct` tracks labels 15 and 21, the limiting pair for the **two scalar axes**, across conditions.

The [proof guide](PROOFS.md) covers exact statements under the ideal mathematical definitions. The numerical solver, random draws, scoring and their interpretation are reproducible computations. Lean does not validate the physical assumptions or the individual floating-point trials.
