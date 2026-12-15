import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem six5_1_0_0_0_7 : (atRow 5).turn.window 0 0 0 1 5 7 = true := by decide +kernel
theorem six5_1_0_0_0_8 : (atRow 5).turn.window 0 0 0 1 5 8 = true := by decide +kernel
theorem six5_1_0_0_0_9 : (atRow 5).turn.window 0 0 0 1 5 9 = true := by decide +kernel
theorem six5_1_0_0_0_10 : (atRow 5).turn.window 0 0 0 1 5 10 = true := by decide +kernel
theorem six5_1_0_0_0_11 : (atRow 5).turn.window 0 0 0 1 5 11 = true := by decide +kernel
theorem six5_1_0_0_0_12 : (atRow 5).turn.window 0 0 0 1 5 12 = true := by decide +kernel
theorem six5_1_0_0_0_13 : (atRow 5).turn.window 0 0 0 1 5 13 = true := by decide +kernel
theorem six5_1_0_0_0_14 : (atRow 5).turn.window 0 0 0 1 5 14 = true := by decide +kernel

end Diffraction.Optics.Checks
