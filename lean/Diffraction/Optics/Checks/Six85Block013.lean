import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem six85_1_0_0_0_21 : (atRow 85).turn.window 0 0 0 1 6 21 = true := by decide +kernel
theorem six85_1_0_0_0_22 : (atRow 85).turn.window 0 0 0 1 6 22 = true := by decide +kernel
theorem six85_1_0_0_0_23 : (atRow 85).turn.window 0 0 0 1 6 23 = true := by decide +kernel
theorem six85_1_0_0_0_24 : (atRow 85).turn.window 0 0 0 1 6 24 = true := by decide +kernel
theorem six85_1_0_0_0_25 : (atRow 85).turn.window 0 0 0 1 6 25 = true := by decide +kernel
theorem six85_1_0_0_0_26 : (atRow 85).turn.window 0 0 0 1 6 26 = true := by decide +kernel
theorem six85_1_0_0_0_27 : (atRow 85).turn.window 0 0 0 1 6 27 = true := by decide +kernel
theorem six85_1_0_0_0_28 : (atRow 85).turn.window 0 0 0 1 6 28 = true := by decide +kernel

end Diffraction.Optics.Checks
