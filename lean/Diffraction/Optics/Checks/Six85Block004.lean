import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem six85_0_0_0_0_32 : (atRow 85).window 0 0 0 1 6 32 = true := by decide +kernel
theorem six85_0_0_0_0_33 : (atRow 85).window 0 0 0 1 6 33 = true := by decide +kernel
theorem six85_0_0_0_0_34 : (atRow 85).window 0 0 0 1 6 34 = true := by decide +kernel
theorem six85_0_0_0_0_35 : (atRow 85).window 0 0 0 1 6 35 = true := by decide +kernel
theorem six85_0_0_0_0_36 : (atRow 85).window 0 0 0 1 6 36 = true := by decide +kernel
theorem six85_0_0_0_0_37 : (atRow 85).window 0 0 0 1 6 37 = true := by decide +kernel
theorem six85_0_0_0_0_38 : (atRow 85).window 0 0 0 1 6 38 = true := by decide +kernel
theorem six85_0_0_0_0_39 : (atRow 85).window 0 0 0 1 6 39 = true := by decide +kernel

end Diffraction.Optics.Checks
