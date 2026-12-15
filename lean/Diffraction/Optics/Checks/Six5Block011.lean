import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem six5_1_0_3_360 : (atRow 5).turn.slice 0 3 360 450 = true := by decide +kernel
theorem six5_1_0_3_450 : (atRow 5).turn.slice 0 3 450 540 = true := by decide +kernel
theorem six5_1_0_3_540 : (atRow 5).turn.slice 0 3 540 630 = true := by decide +kernel
theorem six5_1_0_3_630 : (atRow 5).turn.slice 0 3 630 720 = true := by decide +kernel
theorem six5_1_0_3_720 : (atRow 5).turn.slice 0 3 720 810 = true := by decide +kernel
theorem six5_1_0_3_810 : (atRow 5).turn.slice 0 3 810 900 = true := by decide +kernel
theorem six5_1_1_0_0 : (atRow 5).turn.swap.slice 1 0 0 1 = true := by decide +kernel
theorem six5_1_1_1_0 : (atRow 5).turn.swap.slice 1 1 0 30 = true := by decide +kernel

end Diffraction.Optics.Checks
