import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem six97_0_0_1_0 : (atRow 97).slice 0 1 0 36 = true := by decide +kernel
theorem six97_0_0_2_0 : (atRow 97).slice 0 2 0 648 = true := by decide +kernel
theorem six97_0_0_2_648 : (atRow 97).slice 0 2 648 1296 = true := by decide +kernel
theorem six97_0_0_3_0 : (atRow 97).slice 0 3 0 108 = true := by decide +kernel
theorem six97_0_0_3_108 : (atRow 97).slice 0 3 108 216 = true := by decide +kernel
theorem six97_0_0_3_216 : (atRow 97).slice 0 3 216 324 = true := by decide +kernel
theorem six97_0_0_3_324 : (atRow 97).slice 0 3 324 432 = true := by decide +kernel
theorem six97_0_0_3_432 : (atRow 97).slice 0 3 432 540 = true := by decide +kernel

end Diffraction.Optics.Checks
