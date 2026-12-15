import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem six97_1_0_0_0_21 : (atRow 97).turn.window 0 0 0 1 5 21 = true := by decide +kernel
theorem six97_1_0_0_0_22 : (atRow 97).turn.window 0 0 0 1 5 22 = true := by decide +kernel
theorem six97_1_0_0_0_23 : (atRow 97).turn.window 0 0 0 1 5 23 = true := by decide +kernel
theorem six97_1_0_0_0_24 : (atRow 97).turn.window 0 0 0 1 5 24 = true := by decide +kernel
theorem six97_1_0_0_0_25 : (atRow 97).turn.window 0 0 0 1 5 25 = true := by decide +kernel
theorem six97_1_0_0_0_26 : (atRow 97).turn.window 0 0 0 1 5 26 = true := by decide +kernel
theorem six97_1_0_0_0_27 : (atRow 97).turn.window 0 0 0 1 5 27 = true := by decide +kernel
theorem six97_1_0_0_0_28 : (atRow 97).turn.window 0 0 0 1 5 28 = true := by decide +kernel

end Diffraction.Optics.Checks
