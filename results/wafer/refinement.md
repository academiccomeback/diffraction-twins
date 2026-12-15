# Resolution follow-up

Specified 14 December 2026 after the periodic nitride study and before running or scoring the eight simultaneous perturbations. The original [protocol](protocol.md) remains the primary analysis. This is an internal record of an added numerical check.

## Edge model check before the simulation

The raster generator initially used the slope of a Gaussian-blurred straight edge to approximate the threshold for any displacement. Its linear extension could give thresholds outside the interval from zero to one. A pre-simulation geometry check flagged material changes more than 25 nm from a nominal boundary in stress settings 2, 5 and 7. Use the Gaussian half-plane response itself at every displacement in every roughness run. This corrects the model before the stress calculations. Regenerate the earlier rough pilot too. Keep the inputs, draws, classifier, detector positions and dose targets fixed. Report the number of changed raster cells outside the 25 nm boundary band. A zero count there does not imply that narrow connections or corners were preserved.

## Added mesh checks

1. Run the two periodic oxide-ridge examples at the same 2.5 nm spacing used for nitride. Keep the same comparison order (0, 1).
2. Repeat the two complete focused libraries of the centered smooth and rough panels at 5 nm. Each has one clean sample and nine deletions. Compare the results of matched libraries with predictions from 10 and 20/3 nm simulations of the corresponding geometry.
3. Repeat all eight combined perturbations on the 20/3 nm grid. Use the same nominal 1 nm mask raster, focus, polarization, illumination, camera displacement, response field and exposure budgets. Each setting includes nine deletions and three possible clean references. Evaluate matched, fixed, before, drift and independent-reference scores. Report both a frozen 10 nm smooth library and a smooth library at 20/3 nm. The latter puts the smooth prediction and the test on the same numerical grid.
4. Use the original 8,192 draws per copy, the same stable seed names and both budgets on every combination of readout and window selection. The two transfer libraries receive identical synthetic readings within a test. Distinct criteria or resolutions can share randomness. The counts of decisions should not be interpreted as counts of independent specimens.
5. Report the primary comparison (one billion photons across the beam, search windows summed) and all matrices even if a secondary mesh or reference changes the ordering. Assess agreement in signal changes relative to the clean panel as well as in absolute powers and decisions.

These checks study sensitivity to discretization. They do not establish continuum convergence or calibrate the model to a physical instrument.
