import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem six97_1_0_0_0_29 : (atRow 97).turn.window 0 0 0 1 5 29 = true := by decide +kernel
theorem six97_1_0_0_0_30 : (atRow 97).turn.window 0 0 0 1 5 30 = true := by decide +kernel
theorem six97_1_0_0_0_31 : (atRow 97).turn.window 0 0 0 1 5 31 = true := by decide +kernel
theorem six97_1_0_1_0 : (atRow 97).turn.slice 0 1 0 36 = true := by decide +kernel
theorem six97_1_0_2_0 : (atRow 97).turn.slice 0 2 0 648 = true := by decide +kernel
theorem six97_1_0_2_648 : (atRow 97).turn.slice 0 2 648 1296 = true := by decide +kernel
theorem six97_1_0_3_0 : (atRow 97).turn.slice 0 3 0 108 = true := by decide +kernel
theorem six97_1_0_3_108 : (atRow 97).turn.slice 0 3 108 216 = true := by decide +kernel

end Diffraction.Optics.Checks
