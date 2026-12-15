import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem six85_1_0_0_0_53 : (atRow 85).turn.window 0 0 0 1 6 53 = true := by decide +kernel
theorem six85_1_0_0_0_54 : (atRow 85).turn.window 0 0 0 1 6 54 = true := by decide +kernel
theorem six85_1_0_0_0_55 : (atRow 85).turn.window 0 0 0 1 6 55 = true := by decide +kernel
theorem six85_1_0_0_0_56 : (atRow 85).turn.window 0 0 0 1 6 56 = true := by decide +kernel
theorem six85_1_0_0_0_57 : (atRow 85).turn.window 0 0 0 1 6 57 = true := by decide +kernel
theorem six85_1_0_0_0_58 : (atRow 85).turn.window 0 0 0 1 6 58 = true := by decide +kernel
theorem six85_1_0_0_0_59 : (atRow 85).turn.window 0 0 0 1 6 59 = true := by decide +kernel
theorem six85_1_0_0_0_60 : (atRow 85).turn.window 0 0 0 1 6 60 = true := by decide +kernel

end Diffraction.Optics.Checks
