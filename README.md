# Diffraction twins

**Equal Fourier intensities, different electrical paths**  
Published by **Saarang Panth** · 13 December 2026 · AI-assisted computational preprint

Two circuits have the same clean diffraction pattern at every frequency. They even touch the electrodes in the same places. One conducts and the other stays open after any one cell changes. That single change can also tell an optical observer which circuit they have.

![Two six-by-nine masks with their shared intensity pattern. The amber circuit has two independent paths, while the teal circuit has no crossing.](output/overview.png)

[Read the paper](output/pdf/diffraction-twins.pdf) · [Download the experiment](https://github.com/academiccomeback/diffraction-twins/releases/download/v1.0.0/experiment.html) · [Original v1.0.0 archive](https://github.com/academiccomeback/diffraction-twins/releases/download/v1.0.0/diffraction-twins.zip) · [Lean proofs](PROOFS.md) · [Review the evidence](REVIEW.md)

**Formal proofs.** This branch extends the original release with Lean proofs of Theorems 2–9 and 11 and the full edit classification in Result 10. [The proof guide](PROOFS.md) links each statement, gives replay instructions and explains which finite searches have a kernel proof. A [second kernel check](PROOFS.md#independent-checks-of-results-211) covers all ten results numbered 2–11. The PDF retains its original account of the first 85 dependency checks.

Open the downloaded [experiment.html](output/experiment.html) in a browser. It works offline without a server or installation. The [review guide](REVIEW.md) maps each claim to its computational evidence, formal proof boundaries and outstanding questions.

## A five-minute experiment

1. Select the 6 × 9 pair. Find the two complete horizontal paths on A. The same left and right contacts on B lead to no crossing. Both clean patterns have 729 ordered pairs of occupied sites and the same 173 nonzero displacement bins.
2. Toggle one site. The electrical answer survives. At the frequency (0, 1/6), one power reading now identifies which design was changed. It generally leaves more than one possible site.
3. Try **Find edits**. It uses 187 intensity samples to recover up to three changed cells in the known pair. Try the four-edit example and the ambiguity at the midpoint of two noisy measurements.
4. Switch to the 26 × 9 pair in **Conductance**. The continuum bounds and mesh approximations refer to an ideal two-material rectangle. They are predictions. There was no physical measurement.
5. Browse **Atlas** for all 262 equivalence classes. **Decoder** is a separate two-exposure idealization using a point reference and extreme numerical precision.

Horizontal position x runs fastest, then y down the picture, then z through layers. Sites are numbered from zero. For width w and height h, the index is x + w(y + hz). A numbered row uses its least significant bit at the left. An occupied site is written as # and an empty site as a dot. A is the conducting mask, B the open one. Electrode contacts may themselves be edited. Optical equivalence is only required before editing unless a return is specified.

## Verify the files

Run all commands from the extracted folder. The archive includes a SHA-256 manifest. Check this first, because regeneration can change file formatting and floating-point outputs.

```text
python -B release.py verify
python -B reproduce.py check
```

Use a 64-bit installation of Python 3.10 or later. The two commands above use only the standard library. The second takes roughly a minute on the development machine, depending on concurrent work. It recreates derived JSON files in results. No compilation, network, GPU, Lean, Python packages or API key is needed for this check.

The short check independently constructs the job manifests. It compares all planar classes and the 3D outputs job by job, validates every representative, tests the examples and cut sets, reconstructs the edit tables to radius three and checks the larger-radius witnesses. It also recomputes all 32 exact trial energies, verifies the two clean ambiguities for the small and repeated designs, checks the nine minimum-distance witnesses, and checks the archived Lean and search records for consistency.

Reading a transcript cannot prove that a program found every solution. To regenerate the searches or replay Lean use the commands below. The [review guide](REVIEW.md) distinguishes these different levels of verification.

## Repeat selected computations

| Command | What it does |
|---|---|
| `python -B src/certify.py` | Recompute the eight continuum intervals from the exact stored trial fields, using integers and fractions. |
| `python -B tests/returns.py --all` | Compare complete integer products for every radius-three cross-source return in the atlas and the radius-four returns in the 6 × 9 pair. |
| `python -B tests/gaps.py` | Audit all nine minimum squared distances with an independent Euclidean search tree. Requires NumPy and SciPy. |
| `python -B reproduce.py demo` | Rebuild the standalone HTML from ui and results. Run the JavaScript optical and path tests and all 52,580 blind classifications with Node.js. |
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

The first command fetches the pinned dependencies and relevant Mathlib build cache. The second builds the [full import tree](lean/Diffraction.lean), repeats the 85 original queries, audits the new modules and invokes leanchecker in normal and fresh modes. See the [current proof index](results/lean/index.txt) and [claim-by-claim guide](PROOFS.md). The proofs include all eight continuum enclosures, the nine minimum squared RMS distances, the sharp error thresholds and the 26 × 9 two-edit classification. Lean also proves the reduction to a finite factor search and the job counts. The exclusions of smaller boxes still depend on the search calculations in this revision.

## Environment and provenance

The reference run used Windows x86-64, Python 3.12.7, NumPy 1.26.4, SciPy 1.13.1, Clang 20.1.0-rc2, Node.js 22.13.0 and Tectonic 0.17.0. Python 3.12 with ReportLab 4.4.9 and pypdf 6.21.4 was used for PDF production. Sources and data are generated from the displayed integer masks. The bibliography on page 27 links the literature and software. The mathematical scope and the direct predecessor on periodic transport are discussed on page 26. No claim of historical priority, independent peer review or laboratory validation is made.
