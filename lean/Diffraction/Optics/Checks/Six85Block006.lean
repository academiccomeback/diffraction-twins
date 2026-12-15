import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem six85_0_0_0_0_48 : (atRow 85).window 0 0 0 1 6 48 = true := by decide +kernel
theorem six85_0_0_0_0_49 : (atRow 85).window 0 0 0 1 6 49 = true := by decide +kernel
theorem six85_0_0_0_0_50 : (atRow 85).window 0 0 0 1 6 50 = true := by decide +kernel
theorem six85_0_0_0_0_51 : (atRow 85).window 0 0 0 1 6 51 = true := by decide +kernel
theorem six85_0_0_0_0_52 : (atRow 85).window 0 0 0 1 6 52 = true := by decide +kernel
theorem six85_0_0_0_0_53 : (atRow 85).window 0 0 0 1 6 53 = true := by decide +kernel
theorem six85_0_0_0_0_54 : (atRow 85).window 0 0 0 1 6 54 = true := by decide +kernel
theorem six85_0_0_0_0_55 : (atRow 85).window 0 0 0 1 6 55 = true := by decide +kernel

end Diffraction.Optics.Checks
