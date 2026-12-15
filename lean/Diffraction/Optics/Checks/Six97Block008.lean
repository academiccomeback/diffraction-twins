import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem six97_1_0_0_0_13 : (atRow 97).turn.window 0 0 0 1 5 13 = true := by decide +kernel
theorem six97_1_0_0_0_14 : (atRow 97).turn.window 0 0 0 1 5 14 = true := by decide +kernel
theorem six97_1_0_0_0_15 : (atRow 97).turn.window 0 0 0 1 5 15 = true := by decide +kernel
theorem six97_1_0_0_0_16 : (atRow 97).turn.window 0 0 0 1 5 16 = true := by decide +kernel
theorem six97_1_0_0_0_17 : (atRow 97).turn.window 0 0 0 1 5 17 = true := by decide +kernel
theorem six97_1_0_0_0_18 : (atRow 97).turn.window 0 0 0 1 5 18 = true := by decide +kernel
theorem six97_1_0_0_0_19 : (atRow 97).turn.window 0 0 0 1 5 19 = true := by decide +kernel
theorem six97_1_0_0_0_20 : (atRow 97).turn.window 0 0 0 1 5 20 = true := by decide +kernel

end Diffraction.Optics.Checks
