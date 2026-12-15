import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem six85_1_0_0_0_5 : (atRow 85).turn.window 0 0 0 1 6 5 = true := by decide +kernel
theorem six85_1_0_0_0_6 : (atRow 85).turn.window 0 0 0 1 6 6 = true := by decide +kernel
theorem six85_1_0_0_0_7 : (atRow 85).turn.window 0 0 0 1 6 7 = true := by decide +kernel
theorem six85_1_0_0_0_8 : (atRow 85).turn.window 0 0 0 1 6 8 = true := by decide +kernel
theorem six85_1_0_0_0_9 : (atRow 85).turn.window 0 0 0 1 6 9 = true := by decide +kernel
theorem six85_1_0_0_0_10 : (atRow 85).turn.window 0 0 0 1 6 10 = true := by decide +kernel
theorem six85_1_0_0_0_11 : (atRow 85).turn.window 0 0 0 1 6 11 = true := by decide +kernel
theorem six85_1_0_0_0_12 : (atRow 85).turn.window 0 0 0 1 6 12 = true := by decide +kernel

end Diffraction.Optics.Checks
