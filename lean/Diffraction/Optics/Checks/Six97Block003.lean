import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem six97_0_0_0_0_24 : (atRow 97).window 0 0 0 1 5 24 = true := by decide +kernel
theorem six97_0_0_0_0_25 : (atRow 97).window 0 0 0 1 5 25 = true := by decide +kernel
theorem six97_0_0_0_0_26 : (atRow 97).window 0 0 0 1 5 26 = true := by decide +kernel
theorem six97_0_0_0_0_27 : (atRow 97).window 0 0 0 1 5 27 = true := by decide +kernel
theorem six97_0_0_0_0_28 : (atRow 97).window 0 0 0 1 5 28 = true := by decide +kernel
theorem six97_0_0_0_0_29 : (atRow 97).window 0 0 0 1 5 29 = true := by decide +kernel
theorem six97_0_0_0_0_30 : (atRow 97).window 0 0 0 1 5 30 = true := by decide +kernel
theorem six97_0_0_0_0_31 : (atRow 97).window 0 0 0 1 5 31 = true := by decide +kernel

end Diffraction.Optics.Checks
