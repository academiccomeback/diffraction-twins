# Diffraction twins

**Equal Fourier intensities, different electrical paths**  
Published by **Saarang Panth** · Second edition · 14 December 2026 · AI-assisted computational preprint

Two patterns have identical diffraction intensities at every frequency in a scalar model. They even meet the electrodes at exactly the same sites. One conducts and the other stays open after any one cell changes. Yet that same change can reveal the design to a detector that could never distinguish the clean patterns.

![Two six-by-nine masks with their shared intensity pattern. The amber circuit has two independent paths, while the teal circuit has no crossing.](output/overview.png)

[Study guide](https://diffraction.academiccomeback.com/) · [Read the paper](output/pdf/diffraction-twins.pdf) · [Download the experiment](https://github.com/academiccomeback/diffraction-twins/releases/download/v2.0.1/experiment.html) · [Research archive](https://github.com/academiccomeback/diffraction-twins/releases/download/v2.0.1/diffraction-twins.zip) · [Lean proofs](PROOFS.md) · [Optical inspection](INSPECTION.md) · [Wafer simulations](WAFER.md) · [Review guide](REVIEW.md)

**Version 2.0.1** updates the silicon data link, clarifies the scope of the numerical experiments on page 18 and adds direct links on the cover. The proof files, results, page numbers and figures are unchanged. The [original second edition](https://github.com/academiccomeback/diffraction-twins/releases/tag/v2.0.0) remains available.

**How small can the patterns be?** A 6 × 9 rectangle suffices. It has 54 sites and each design occupies 27 of them. The smaller boxes are ruled out by proof. [Result 1](output/pdf/diffraction-twins.pdf#page=2) gives six exact minima and the [proof guide](PROOFS.md) explains how the classification checks every case.

**Can this help locate a fault?** On a finite panel of nine copies, an edit at the same local site in different copies gives identical data at every reciprocal order, even with phase. Two additional directions break that tie. In one simulated test at a fixed expected clean count, four orders recover the source, site and copy in 10.63% of trials. Six spots recover them in 90.24%. [See the worked example](INSPECTION.md) and explore how a wave simulation with depth can distinguish even the pristine patterns.

**What happens on silicon?** The isolated fault, the light source and the camera now have a size. The [wafer study](WAFER.md) follows a known local deletion through the wave calculation and shows how to read the six measurements from one exposure. [Give the camera an intact option](WAFER.md#what-if-nothing-is-missing) and see how often it sounds a false alarm. [Move the cutoff](https://diffraction.academiccomeback.com/#cutoff) to see why a clean panel can score higher than a damaged one. A separate transparent-conductor experiment asks whether the intended open circuit can have a buried connection. Moving a narrow connection closer to the pads lowers resistance in a uniform model. Allowing conductivity to increase with depth can reverse the answer.

**What is proved?** The 50-page second edition includes Lean proofs for the mathematical results numbered 1–15, including the six minima, the atlas, the arbitrary-edit-budget construction and the detector bounds. A [page-ordered transcript](results/lean/statements.txt) displays the exact hypotheses and definitions. Page 18 describes the audit. The three-row width formula for all gaps remains a conjecture beyond the eleven certified cases. Photon trials and wave calculations are numerical experiments. No physical device was tested.

Open the downloaded [experiment.html](output/experiment.html) locally in a browser. All seven tools work offline. The [first edition](https://github.com/academiccomeback/diffraction-twins/releases/tag/v1.0.0) remains available.

## A five-minute experiment

1. Select the 6 × 9 pair. Find the two complete horizontal paths on A. The same left and right contacts on B lead to no crossing. Both clean patterns have 729 ordered pairs of occupied sites and the same 173 nonzero displacement bins.
2. Toggle one site. The electrical answer survives. At the frequency (0, 1/6), one power reading now identifies which design was changed. It generally leaves more than one possible site.
3. Try **Find edits**. It uses 187 intensity samples to recover up to three changed cells in the known pair. Try the four-edit example and the ambiguity at the midpoint of two noisy measurements.
4. Switch to the 26 × 9 pair in **Conductance**. The continuum bounds and mesh approximations refer to an ideal two-material rectangle. They are predictions. There was no physical measurement.
5. Browse **Atlas** for all 262 equivalence classes. **Decoder** is a separate two-exposure idealization using a point reference and extreme numerical precision.
6. Choose **Inspection**. Keep the missing square in the same local position and switch copies. Then change from *Four orders* to *Six spots*. Watch the last two readings.
7. In **Wafer**, compare the two predicted diffraction patterns for a material stack. Try the camera example. Then choose *Look below the surface* and move down through the conductor to find a hidden bridge.

Horizontal position x runs fastest, then y down the picture, then z through layers. Sites are numbered from zero. For width w and height h, the index is x + w(y + hz). A numbered row uses its least significant bit at the left. An occupied site is written as # and an empty site as a dot. A is the conducting mask, B the open one. Electrode contacts may themselves be edited. Optical equivalence is only required before editing unless a return is specified.

## Verify the files

Run all commands from the extracted folder. The archive includes a SHA-256 manifest. Check this first, because regeneration can change file formatting and floating-point outputs.

```text
python -B release.py verify
python -B reproduce.py check
```

Use a 64-bit installation of Python 3.10 or later. The two commands above use only the standard library. The second recreates derived JSON files in results. No compilation, network, GPU, Lean, Python packages or API key is needed for this check.

The short check independently constructs the job manifests. It compares all planar classes and the 3D outputs job by job, validates every representative, tests the examples and cut sets, reconstructs the edit tables to radius three and checks the larger-radius witnesses. It also recomputes all 32 exact trial energies, verifies the two clean ambiguities for the small and repeated designs, checks the nine minimum-distance witnesses, and checks the archived Lean and search records for consistency. The inspection checks recalculate all ideal signatures, rescore the noiseless wave predictions and match the printed tables to archived counts. The wafer checks cover the material data, camera settings, confusion matrices, terminal currents, sidewalls and numerical diagnostics.

Reading a transcript cannot prove that a program found every solution. To regenerate the searches or replay Lean use the commands below. The [review guide](REVIEW.md) distinguishes these different levels of verification.

## Repeat selected computations

| Command | What it does |
|---|---|
| `python -B src/certify.py` | Recompute the eight continuum intervals from the exact stored trial fields, using integers and fractions. |
| `python -B tests/returns.py --all` | Compare complete integer products for every radius-three cross-source return in the atlas and the radius-four returns in the 6 × 9 pair. |
| `python -B tests/gaps.py` | Audit all nine minimum squared distances with an independent Euclidean search tree. Requires NumPy and SciPy. |
| `python -B reproduce.py inputs` | Match Lean inputs to the archived data and regenerate deterministic proof inputs in a temporary tree. |
| `python -B reproduce.py coupon -j 1` | Repeat scalar, finite-panel and periodic photon trials with NumPy and SciPy. |
| `python -B reproduce.py coupon --solve -j 2` | Also repeat the wave solver and numerical controls. See [dependencies and tolerances](INSPECTION.md#replay-and-data-dictionary). |
| `python -B reproduce.py wafer -j 1` | Repeat the camera decisions and numerical controls from archived powers. The optional `--solve` also needs an OpenCL device with sufficient memory. See [wafer replay](WAFER.md#replay). |
| `python -B reproduce.py demo` | Rebuild the standalone HTML from ui and results. Run the JavaScript optical and path tests and all 52,580 blind classifications with Node.js. Check all three inspection modes and compare the wafer displays with the archived records. |
| `python -B reproduce.py analysis` | Regenerate the Poisson predictions, tile checks, finite-volume solutions and trial fields using NumPy and SciPy. Run in a copy if retaining the supplied certificates. |
| `python -B reproduce.py paper` | Regenerate the figures and PDF, check links, page structure and text bounds, and render every page to tmp/pdfs. |

The paper build uses ReportLab, Pillow, NumPy, pypdf, pdfplumber, Tectonic and pdftoppm from Poppler. It uses the Windows installations of Segoe UI, Georgia and Consolas, with a DejaVu fallback on Linux. Font and TeX differences may affect line breaks. The checked PDF is supplied. Tectonic may download its bundle on first use.

## Recompute the searches

A modern C++20 compiler with 128-bit integer support is needed. The default is clang++. On an x86-64 machine without the relevant CPU instructions or if compilation fails in an intrinsic, use `--portable`. This disables the optimized carryless multiply and bit scatter. The native programs do not need a GPU. Output is written under build/rerun and compared with the archived records independent of worker order.

```text
python -B reproduce.py search -j 8 --portable --cases replay55 compare margin
python -B reproduce.py search -j 8 --cases boxes55 rows55 replay55 strips
python -B reproduce.py search -j 8 --cases sections volume56 volume63 extended compare
python -B reproduce.py search -j 8 --cases three_rows three_more
python -B reproduce.py search -j 4 --cases radius nearby matched
python -B reproduce.py search -j 8
```

The last command runs all cases. Adjust the worker count to your hardware. A full rerun can take hours. For orientation, an eight-worker portable run here took about 17 seconds for the independent planar search, 6 minutes for the first planar box engine and 2 minutes for the 3D section engine. Extended band searches, the three-row widths through 82 and the two radius-eight edit balls can take much longer. Some jobs use one worker. The matched search alone needs about 8 GiB for the largest table even with one worker. Leave additional memory for the system. The package stores the per-partition counts and order-independent SHA-256 sums for that run. It regenerates the full candidate log and verifies each match when requested.

* **boxes55, rows55** use signed-factor reduction modulo two and separate line quotients. **replay55** is the second planar engine.
* **sections** covers every spatial job through volume 72. **volume56, volume63, extended** cover the same range with a separate graph and correlation implementation. **compare** repeats five end-band jobs with the depth-two shortcut used on three large extended jobs.
* **strips** checks areas through 36 with one full row against an empty column. **three_rows, three_more** enumerate symbol profiles for 1 to 11 gaps.
* **margin** scans the 1,382,301,909 relevant label comparisons. **radius** handles the 21 cases with no match through three edits. **nearby** enumerates all tight subboxes for the two exceptional constrained returns. **matched** independently compares equal-contact edit sets through eight changes for each.

## Replay the formal proofs

Use the toolchain specified by [lean/lean-toolchain](lean/lean-toolchain). The project was checked with Lean 4.33.1 and pinned Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. Put the matching Lean bin directory on PATH or use elan. A compact directory path helps on Windows. Git and network access are required for missing dependencies. No compiled caches or machine-specific paths are required in this package.

```text
python -B reproduce.py cache
python -B reproduce.py lean
```

The first command fetches the pinned dependencies and relevant Mathlib build cache. The second builds the [full import tree](lean/Diffraction.lean), repeats the [85 original queries](lean/Audit.lean), checks the [dependency index](results/lean/index.txt) and [printed statements](results/lean/statements.txt) against live Lean output, then runs the pinned Lean checker in a [separate process for each module](tests/lean_modules.py). Sixty additional groups run with `--fresh`. These include the 665 enumeration batches and other major computations. The [proof guide](PROOFS.md) details exactly which checks cover which modules.

**Allow substantial memory, disk space and time.** The 1,496 project modules include large generated certificates. A complete build and both replay passes can take many hours or longer. Use `-j 1` on a machine with limited memory. The runner defaults to two threads for the build and two single-threaded checker processes for the per-module replay. For just the full build, dependency audit and per-module replay use `python -B reproduce.py lean --fresh none`. You can then replay selected groups individually. The short archived-record check above uses no Lean installation.

## Environment and provenance

The original run used Windows x86-64, Python 3.12.7, NumPy 1.26.4, SciPy 1.13.1, Clang 20.1.0-rc2, Node.js 22.13.0 and Tectonic 0.17.0. Python 3.12 with ReportLab 4.4.9 and pypdf 6.10.0 was used to produce the corrected PDF. Sources and data are generated from the displayed integer masks. The optical calculations used grcwa 0.1.2 and PyOpenCL 2026.1.5. See [materials, sources, credit and license](WAFER.md) for the external inputs. For the [wafer replay](WAFER.md#replay), install SciPy 1.15.3 to satisfy PyAMG 5.4.1. The wafer notes explain the original environment, the compatibility checks and the computing requirements. The bibliography on pages 48–50 links the literature and software. The mathematical scope and the direct predecessor on periodic transport are discussed on page 26. No claim of historical priority, independent peer review or laboratory validation is made.
