# Can the panel be intact?

Supplement to the [equal-dose study](protocol.md), 14 December 2026. The original nine-choice question remains the primary test. This follow-up was designed after the initial camera experiments, while the perturbation fields were being generated and before scoring those eight settings. It is an internal design note. No wafer measurements or external preregistration are involved.

## Decision rule

Allow a tenth answer, **intact**. The only possible fault is still the same local deletion in one copy of A. Give the rule the smooth, centered prediction bank and one billion expected incident photons in total. Retain both sets of six summed windows, including the set selected by the original scalar search. Keep the same illumination, sensor and field conventions as in the [refinement plan](refinement.md).

Use the existing one-image shifted Poisson score or the two-image weighted squared distance. Compare each candidate with the predicted intact panel. For one image take its increase in log score. For a pair take half the decrease in weighted squared distance, with zero predicted change under the intact hypothesis. Take the largest of the nine gains as the alarm statistic. Report the maximizing position only if the statistic strictly exceeds a fixed threshold. This is a threshold on the whole decision. No independence assumption about the nine scores is needed.

## Calibration and testing

For each layout, mesh of the prediction bank and imaging rule, draw 65,536 separate clean observations under the predicted smooth, centered beam. Include independent 0.5% rms illumination errors on all exposures and no residual per-site error in the nominal calibration. In each two-image decision both visits have the same nominal clean signal. For a target of 1% false alarms, use the entry of rank ceil(0.99 × 65,537) in ascending order, starting at 1. Never retune for a stress setting. The nominal target is a design choice. It is not a promise about other panels.

* Check a fresh nominal control at each bank spacing with the single-image rule and the same-panel pair.
* Test all eight perturbations at 10 nm using 10 nm predictions. Repeat on the finer grid, using both prediction banks on the same test measurements. Compare one image and the three types of reference (same panel, beam displaced, different print). Keep the reference protocol unchanged when testing a clean final panel.
* Give each test 73,728 intact decisions and 8,192 decisions for each deletion. Use new streams for calibration and intact tests. For the nine deletions replay exactly the draws in the original transfer matrices. Check that removing the threshold exactly recovers every entry in their nine-by-nine matrices. No selector uses a test label. Repeated observations of a fixed structure do not create additional specimens.

Report false alarms among clean observations, and misses, detections at a wrong position and detections at the correct position among deletions. Give the full ten-by-ten matrices and results for each setting. Average over the eight with equal weights. Do not collapse the two populations into a single accuracy or infer a defect prevalence. This study does not cover unknown fault shapes, multiple deletions or unmodeled wafer backgrounds.
