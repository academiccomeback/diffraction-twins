import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem six5_1_0_0_0_31 : (atRow 5).turn.window 0 0 0 1 5 31 = true := by decide +kernel
theorem six5_1_0_1_0 : (atRow 5).turn.slice 0 1 0 30 = true := by decide +kernel
theorem six5_1_0_2_0 : (atRow 5).turn.slice 0 2 0 450 = true := by decide +kernel
theorem six5_1_0_2_450 : (atRow 5).turn.slice 0 2 450 900 = true := by decide +kernel
theorem six5_1_0_3_0 : (atRow 5).turn.slice 0 3 0 90 = true := by decide +kernel
theorem six5_1_0_3_90 : (atRow 5).turn.slice 0 3 90 180 = true := by decide +kernel
theorem six5_1_0_3_180 : (atRow 5).turn.slice 0 3 180 270 = true := by decide +kernel
theorem six5_1_0_3_270 : (atRow 5).turn.slice 0 3 270 360 = true := by decide +kernel

end Diffraction.Optics.Checks
