import Diffraction

/-! The type of each selected result is printed by Lean. Definitions
that specify the conventions are included alongside the statements.
Only the declarations under Diffraction are inputs to the proofs. -/
set_option format.width 108
set_option pp.proofs false

-- Page 2 · The optical measurement and the six minima
#check @Diffraction.Recovery.sites_power_iff
#print Diffraction.Routing.Cross
#print Diffraction.Enumeration.Robust
#check @Diffraction.Atlas.robust_iff
#print Diffraction.Enumeration.ExactMinima
#check @Diffraction.Enumeration.result1
#check @Diffraction.Enumeration.minima_bounds
#check @Diffraction.Enumeration.minimizers
#check @Diffraction.Recovery.cell_factor
#check @Diffraction.Recovery.comparison
#check @Diffraction.Recovery.common_background

-- Page 3 · The 54-site pair and the minimum with a direct sum
#check @Diffraction.Atlas.plane_counts
#check @Diffraction.Atlas.figure_one
#check @Diffraction.Direct.plane_gcd
#print Diffraction.Enumeration.AlignedPlanar
#check @Diffraction.Enumeration.planar_direct
#check @Diffraction.Enumeration.planar_classification

-- Page 4 · One edit and the separating frequencies
#check @Diffraction.Recovery.theorem2
#check @Diffraction.Recovery.single_edit_separates
#check @Diffraction.Fault.sixth_readings
#check @Diffraction.Recovery.one_angle_plane
#check @Diffraction.Recovery.one_angle_volume
#check @Diffraction.Recovery.Levels.plane_amplitudes
#check @Diffraction.Recovery.Levels.planeA_exact
#check @Diffraction.Recovery.Levels.planeB_exact
#check @Diffraction.Recovery.Levels.plane_margin
#check @Diffraction.Recovery.Levels.spatial_margin
#check @Diffraction.Recovery.Levels.stacked_margin
#check @Diffraction.Recovery.Levels.corners_margin
#check @Diffraction.Recovery.Levels.two_changes

-- Page 5 · Independent deletion and addition budgets
#check @Diffraction.Family.theorem3
#check @Diffraction.Family.area_counts
#check @Diffraction.Family.area_lower

-- Page 6 · Quarter-turn measurement and the noise model
#check @Diffraction.Family.theorem4
#check @Diffraction.Family.quarter_decodes
#check @Diffraction.Recovery.Shot.row_correct
#check @Diffraction.Recovery.Shot.fixed_gain
#check @Diffraction.Recovery.Shot.fixed_budget
#check @Diffraction.Recovery.Shot.plane_16
#check @Diffraction.Recovery.Shot.plane_64
#check @Diffraction.Recovery.Shot.plane_128
#check @Diffraction.Recovery.Shot.plane_2048
#check @Diffraction.Recovery.Shot.forced_16
#check @Diffraction.Recovery.Shot.forced_64
#check @Diffraction.Recovery.Shot.forced_128
#check @Diffraction.Recovery.Shot.forced_2048
#check @Diffraction.Recovery.Shot.repeater_16
#check @Diffraction.Recovery.Shot.repeater_64
#check @Diffraction.Recovery.Shot.repeater_128
#check @Diffraction.Recovery.Shot.repeater_2048
#check @Diffraction.Recovery.Levels.forced_margin
#check @Diffraction.Recovery.Levels.repeater_margin
#check @Diffraction.Recovery.Levels.attained_margins
#check @Diffraction.Recovery.Levels.repeater_tolerance
#check @Diffraction.Recovery.Levels.even_failure

-- Page 7 · Three-row width
#print Diffraction.Family.Three.Admissible
#check @Diffraction.Family.width_attained
#check @Diffraction.Family.theorem5
#check @Diffraction.Family.within_percent

-- Page 8 · Finite widths and all minimizers through eleven gaps
#check @Diffraction.Family.rounded_table
#check @Diffraction.Family.RowRecord.profile_count
#check @Diffraction.Family.RowRecord.instrumentation
#check @Diffraction.Family.finite_width
#check @Diffraction.Family.finite_class
#check @Diffraction.Family.finite_table
#check @Diffraction.Family.orientation_total
#check @Diffraction.Family.all_hits
#check @Diffraction.Family.small_mask_unique
#check @Diffraction.Family.small_seed

-- Page 9 · Voltage, current and the discrete comparison
#print Diffraction.Continuum.Along
#print Diffraction.Continuum.Admissible
#print Diffraction.Continuum.conductance
#check @Diffraction.Continuum.theorem6
#check @Diffraction.Continuum.example_lower_bound
#check @Diffraction.Continuum.exists_minimum
#print Diffraction.Continuum.Stationary
#check @Diffraction.Continuum.current_eq
#check @Diffraction.Continuum.physical_solution
#check @Diffraction.Continuum.section_ratio
#check @Diffraction.Continuum.ratio_rescale
#check @Diffraction.Volume.controls
#check @Diffraction.Volume.Reports.diagnostics
#check @Diffraction.Volume.Reports.maxima
#check @Diffraction.Volume.Check.repeater_1_rounded
#check @Diffraction.Volume.Check.repeater_32_rounded
#check @Diffraction.Volume.Check.plane_1_rounded
#check @Diffraction.Volume.Check.plane_64_rounded
#check @Diffraction.Continuum.section_current_eq
#check @Diffraction.Continuum.drive_minimum
#check @Diffraction.Continuum.minimum_unique
#check @Diffraction.Continuum.conductance_rescale

-- Page 10 · Continuum enclosures from trial fields
#check @Diffraction.Continuum.enclosure
#check @Diffraction.Continuum.Check.strip_1000
#check @Diffraction.Continuum.Check.strip_1000000
#check @Diffraction.Continuum.Check.repeater_1000
#check @Diffraction.Continuum.Check.repeater_1000000
#check @Diffraction.Continuum.Check.long_1000
#check @Diffraction.Continuum.Check.long_1000000
#check @Diffraction.Continuum.Check.plane_1000
#check @Diffraction.Continuum.Check.plane_1000000
#print Diffraction.Continuum.Transverse
#check @Diffraction.Continuum.sobolev_determinant
#check @Diffraction.Continuum.sobolev_lower
#check @Diffraction.Continuum.sobolev_weighted
#check @Diffraction.Continuum.sobolev_enclosure

-- Page 11 · Paths that must change layers
#check @Diffraction.Atlas.axes_mixed
#check @Diffraction.Atlas.figure6_mixed
#check @Diffraction.Atlas.corner_example
#check @Diffraction.Atlas.figure_six
#check @Diffraction.Routing.Figure6.base_distances
#check @Diffraction.Fault.quarter_readings

-- Page 12 · Tile replacement and sharpness
#check @Diffraction.Routing.theorem7
#check @Diffraction.Routing.gap_lift_fixed
#check @Diffraction.Routing.Figure6.sharpness

-- Page 13 · Reference and complement measurements
#check @Diffraction.Recovery.theorem8
#check @Diffraction.Recovery.complements_separate
#check @Diffraction.Recovery.two_references
#check @Diffraction.Recovery.external_point
#print Diffraction.Recovery.pedestal
#check @Diffraction.Recovery.pedestal_separates
#check @Diffraction.Recovery.external_point_box

-- Page 14 · Exact image retrieval and its precision cost
#check @Diffraction.Recovery.theorem9
#check @Diffraction.Recovery.figure_readings
#check @Diffraction.Recovery.Exact.rounding_failure
#check @Diffraction.Recovery.spacing_lower
#check @Diffraction.Recovery.spacing_upper
#check @Diffraction.Recovery.spacing_sharp_18

-- Page 15 · From masks to signed and binary factors
#check @Diffraction.Enumeration.shared_spans
#check @Diffraction.Enumeration.factor_padded
#check @Diffraction.Enumeration.primitive_factor
#check @Diffraction.Enumeration.signed_and_parity
#check @Diffraction.Enumeration.covered

-- Page 16 · Line groups, bands and two-dimensional sections
#check @Diffraction.Enumeration.Problem.lines
#check @Diffraction.Enumeration.Problem.plane_jobs
#check @Diffraction.Enumeration.fixed_lag

-- Page 17 · Exhaustive classification and recorded engine totals
#check @Diffraction.Enumeration.Manifest.coverage
#check @Diffraction.Enumeration.Manifest.spatial_split
#check @Diffraction.Enumeration.classification
#check @Diffraction.Enumeration.sorted_classification
#check @Diffraction.Enumeration.Survey.all_pairs
#check @Diffraction.Enumeration.Survey.all_classes
#check @Diffraction.Enumeration.Survey.table
#check @Diffraction.Enumeration.Survey.totals
#check @Diffraction.Enumeration.Records.planar_jobs
#check @Diffraction.Enumeration.Records.spatial_jobs
#check @Diffraction.Enumeration.Records.recorded_counts
#check @Diffraction.Enumeration.Records.recorded_hits

-- Page 18 · From encodings to sites and displacements
#check @Diffraction.Enumeration.Grid.pixels_encode
#check @Diffraction.Enumeration.Grid.encode_pixels
#check @Diffraction.Recovery.stride2_inj
#check @Diffraction.Recovery.stride3_inj

-- Page 19 · Returns and exact identification
#check @Diffraction.Returns.result10
#check @Diffraction.Returns.identify_coordinates
#check @Diffraction.Returns.spectra_three
#check @Diffraction.Returns.spectra_four
#check @Diffraction.Direct.changed_spectrum
#check @Diffraction.Direct.delete_tile

-- Page 20 · RMS distance and the decoding boundary
#check @Diffraction.General.grid_parseval
#check @Diffraction.General.integral_parseval
#check @Diffraction.General.grid_eq_integral
#check @Diffraction.Margin.table
#check @Diffraction.Margin.sharp_thresholds

-- Page 21 · The construction at arbitrary edit budget
#print Diffraction.General.Design
#check @Diffraction.General.theorem11
#check @Diffraction.General.design_of_words

-- Page 22 · Horizontal and vertical conditions
#print Diffraction.General.RationalColumns.FieldGood
#check @Diffraction.General.RationalColumns.field_iff
#print Diffraction.General.VGood
#check @Diffraction.General.many_heavy
#check @Diffraction.General.grid_energy

-- Page 23 · Counting horizontal exceptions
#check @Diffraction.General.half_solutions
#check @Diffraction.General.RationalColumns.exists_field_good
#check @Diffraction.General.RationalColumns.failure

-- Page 24 · Probability, scaling and the second decoder
#check @Diffraction.General.vertical_exists
#check @Diffraction.General.sampling
#check @Diffraction.General.area_necessary
#check @Diffraction.General.one_change_rms
#check @Diffraction.General.decode_correct
#check @Diffraction.Double.identify
#check @Diffraction.Double.spectra

-- Page 25 · First returns for all 262 classes
#print Diffraction.Atlas.Optical
#print Diffraction.Atlas.Constrained
#print Diffraction.Atlas.RowResult
#check @Diffraction.Atlas.page25
#check @Diffraction.Atlas.return_table
#check @Diffraction.Atlas.optical_iff
#check @Diffraction.Atlas.working_iff
#check @Diffraction.Atlas.copy_states
#check @Diffraction.Atlas.same_toggles
#check @Diffraction.Atlas.split_sizes
#check @Diffraction.Atlas.exclusion82
#check @Diffraction.Atlas.exclusion146
#check @Diffraction.Atlas.result82
#check @Diffraction.Atlas.result146
#check @Diffraction.Atlas.matchedStates
#check @Diffraction.Atlas.Nearby.schedule
#check @Diffraction.Atlas.Nearby.overlap

-- Page 26 · Finite and periodic measurements
#check @Diffraction.Recovery.Periodic.periodic_of_homometric
#check @Diffraction.Recovery.Periodic.Three.converse_fails
#check @Diffraction.Recovery.Periodic.Three.boundary_changes_crossing
#check @Diffraction.Recovery.power_periodic

-- Page 27 · Two intensities identify a single change
#print Diffraction.Twelfth.frame
#print Diffraction.Twelfth.frequency
#print Diffraction.Twelfth.label
#print Diffraction.Twelfth.reading
#print Diffraction.Twelfth.distance
#print Diffraction.Twelfth.gap
#check @Diffraction.Twelfth.frequencies
#check @Diffraction.Twelfth.reading_eq
#check @Diffraction.Twelfth.gap_range
#check @Diffraction.Twelfth.single_insufficient
#check @Diffraction.Twelfth.grid_optimal
#print Diffraction.Twelfth.error
#print Diffraction.Twelfth.identify
#check @Diffraction.Twelfth.identify_clean
#check @Diffraction.Twelfth.identify_toggle
#check @Diffraction.Twelfth.exact_recovery
#check @Diffraction.Twelfth.ambiguity
#check @Diffraction.Twelfth.grid_ambiguity
#print Diffraction.Twelfth.OffGrid.xroot
#print Diffraction.Twelfth.OffGrid.yroot
#print Diffraction.Twelfth.OffGrid.ray
#check @Diffraction.Twelfth.OffGrid.outside
#check @Diffraction.Twelfth.OffGrid.margin_range
#check @Diffraction.Twelfth.OffGrid.separation
#check @Diffraction.Twelfth.OffGrid.attained
#check @Diffraction.Twelfth.OffGrid.clean
#check @Diffraction.Twelfth.OffGrid.changed
#check @Diffraction.Twelfth.OffGrid.sharp

-- Page 28 · Adding the two diagonal readings
#check @Diffraction.Twelfth.Four.diagonal
#print Diffraction.Twelfth.Four.margin
#print Diffraction.Twelfth.Four.dist4
#check @Diffraction.Twelfth.Four.separation
#check @Diffraction.Twelfth.Four.closest4
#check @Diffraction.Twelfth.Four.more_than_double
#check @Diffraction.Twelfth.Four.unique
#print Diffraction.Recovery.Cell.sinc
#print Diffraction.Recovery.Cell.stripe
#print Diffraction.Recovery.Cell.rectangle
#print Diffraction.Recovery.Cell.pixelsField
#check @Diffraction.Recovery.Cell.positive
#check @Diffraction.Recovery.Cell.stripe_eq
#check @Diffraction.Recovery.Cell.rectangle_eq
#check @Diffraction.Recovery.Cell.translated
#check @Diffraction.Recovery.Cell.square_field
#check @Diffraction.Recovery.Cell.reduced

-- Page 29 · One fault in a finite panel
#print Diffraction.Twelfth.Copies.pattern
#print Diffraction.Twelfth.Copies.rawOrder
#print Diffraction.Twelfth.Copies.scaled
#check @Diffraction.Twelfth.Copies.binary
#check @Diffraction.Twelfth.Copies.cannot_locate
#check @Diffraction.Twelfth.Copies.clean_array
#check @Diffraction.Twelfth.Copies.single_fault
#check @Diffraction.Twelfth.Copies.margins
#check @Diffraction.Twelfth.Copies.sharp
#print Diffraction.Twelfth.Copies.signal
#print Diffraction.Twelfth.Copies.result
#print Diffraction.Twelfth.Copies.allowed
#check @Diffraction.Twelfth.Copies.no_reflection
#check @Diffraction.Twelfth.Copies.locate_full
#check @Diffraction.Twelfth.Copies.unique_full
#print Diffraction.Recovery.Cone.point
#check @Diffraction.Recovery.Cone.complete
#check @Diffraction.Recovery.Cone.tilt
#check @Diffraction.Recovery.Cone.universal
#print Diffraction.Twelfth.Copies.resolves
#check @Diffraction.Twelfth.Copies.solves
#check @Diffraction.Twelfth.Copies.near_axis
#check @Diffraction.Twelfth.Copies.rectangular
#check @Diffraction.Twelfth.Copies.off_order

-- Page 30 · Six readings on the nine-copy panel
#print Diffraction.Twelfth.Tenths.ray
#check @Diffraction.Twelfth.Tenths.cosine_exact
#check @Diffraction.Twelfth.Tenths.projection_sum
#check @Diffraction.Twelfth.Tenths.slot_separation
#check @Diffraction.Twelfth.Tenths.value_at
#check @Diffraction.Twelfth.Tenths.distinct_copy
#print Diffraction.Twelfth.Tenths.sensors
#print Diffraction.Twelfth.Tenths.level
#print Diffraction.Twelfth.Tenths.six
#check @Diffraction.Twelfth.Tenths.orders_exact
#check @Diffraction.Twelfth.Tenths.all_answers
#check @Diffraction.Twelfth.Tenths.answer_count
#check @Diffraction.Twelfth.Tenths.separation
#check @Diffraction.Twelfth.Tenths.attained
#check @Diffraction.Twelfth.Tenths.tolerance
#check @Diffraction.Twelfth.Tenths.tie
#check @Diffraction.Twelfth.Tenths.one_reading
