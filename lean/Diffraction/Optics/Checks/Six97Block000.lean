import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem six97_0_0_0_0_0 : (atRow 97).window 0 0 0 1 5 0 = true := by decide +kernel
theorem six97_0_0_0_0_1 : (atRow 97).window 0 0 0 1 5 1 = true := by decide +kernel
theorem six97_0_0_0_0_2 : (atRow 97).window 0 0 0 1 5 2 = true := by decide +kernel
theorem six97_0_0_0_0_3 : (atRow 97).window 0 0 0 1 5 3 = true := by decide +kernel
theorem six97_0_0_0_0_4 : (atRow 97).window 0 0 0 1 5 4 = true := by decide +kernel
theorem six97_0_0_0_0_5 : (atRow 97).window 0 0 0 1 5 5 = true := by decide +kernel
theorem six97_0_0_0_0_6 : (atRow 97).window 0 0 0 1 5 6 = true := by decide +kernel
theorem six97_0_0_0_0_7 : (atRow 97).window 0 0 0 1 5 7 = true := by decide +kernel

end Diffraction.Optics.Checks
