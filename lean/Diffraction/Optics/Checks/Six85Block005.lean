import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem six85_0_0_0_0_40 : (atRow 85).window 0 0 0 1 6 40 = true := by decide +kernel
theorem six85_0_0_0_0_41 : (atRow 85).window 0 0 0 1 6 41 = true := by decide +kernel
theorem six85_0_0_0_0_42 : (atRow 85).window 0 0 0 1 6 42 = true := by decide +kernel
theorem six85_0_0_0_0_43 : (atRow 85).window 0 0 0 1 6 43 = true := by decide +kernel
theorem six85_0_0_0_0_44 : (atRow 85).window 0 0 0 1 6 44 = true := by decide +kernel
theorem six85_0_0_0_0_45 : (atRow 85).window 0 0 0 1 6 45 = true := by decide +kernel
theorem six85_0_0_0_0_46 : (atRow 85).window 0 0 0 1 6 46 = true := by decide +kernel
theorem six85_0_0_0_0_47 : (atRow 85).window 0 0 0 1 6 47 = true := by decide +kernel

end Diffraction.Optics.Checks
