import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem six85_1_0_0_0_29 : (atRow 85).turn.window 0 0 0 1 6 29 = true := by decide +kernel
theorem six85_1_0_0_0_30 : (atRow 85).turn.window 0 0 0 1 6 30 = true := by decide +kernel
theorem six85_1_0_0_0_31 : (atRow 85).turn.window 0 0 0 1 6 31 = true := by decide +kernel
theorem six85_1_0_0_0_32 : (atRow 85).turn.window 0 0 0 1 6 32 = true := by decide +kernel
theorem six85_1_0_0_0_33 : (atRow 85).turn.window 0 0 0 1 6 33 = true := by decide +kernel
theorem six85_1_0_0_0_34 : (atRow 85).turn.window 0 0 0 1 6 34 = true := by decide +kernel
theorem six85_1_0_0_0_35 : (atRow 85).turn.window 0 0 0 1 6 35 = true := by decide +kernel
theorem six85_1_0_0_0_36 : (atRow 85).turn.window 0 0 0 1 6 36 = true := by decide +kernel

end Diffraction.Optics.Checks
