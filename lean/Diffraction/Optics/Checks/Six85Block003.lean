import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem six85_0_0_0_0_24 : (atRow 85).window 0 0 0 1 6 24 = true := by decide +kernel
theorem six85_0_0_0_0_25 : (atRow 85).window 0 0 0 1 6 25 = true := by decide +kernel
theorem six85_0_0_0_0_26 : (atRow 85).window 0 0 0 1 6 26 = true := by decide +kernel
theorem six85_0_0_0_0_27 : (atRow 85).window 0 0 0 1 6 27 = true := by decide +kernel
theorem six85_0_0_0_0_28 : (atRow 85).window 0 0 0 1 6 28 = true := by decide +kernel
theorem six85_0_0_0_0_29 : (atRow 85).window 0 0 0 1 6 29 = true := by decide +kernel
theorem six85_0_0_0_0_30 : (atRow 85).window 0 0 0 1 6 30 = true := by decide +kernel
theorem six85_0_0_0_0_31 : (atRow 85).window 0 0 0 1 6 31 = true := by decide +kernel

end Diffraction.Optics.Checks
