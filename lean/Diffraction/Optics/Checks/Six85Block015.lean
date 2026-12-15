import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem six85_1_0_0_0_37 : (atRow 85).turn.window 0 0 0 1 6 37 = true := by decide +kernel
theorem six85_1_0_0_0_38 : (atRow 85).turn.window 0 0 0 1 6 38 = true := by decide +kernel
theorem six85_1_0_0_0_39 : (atRow 85).turn.window 0 0 0 1 6 39 = true := by decide +kernel
theorem six85_1_0_0_0_40 : (atRow 85).turn.window 0 0 0 1 6 40 = true := by decide +kernel
theorem six85_1_0_0_0_41 : (atRow 85).turn.window 0 0 0 1 6 41 = true := by decide +kernel
theorem six85_1_0_0_0_42 : (atRow 85).turn.window 0 0 0 1 6 42 = true := by decide +kernel
theorem six85_1_0_0_0_43 : (atRow 85).turn.window 0 0 0 1 6 43 = true := by decide +kernel
theorem six85_1_0_0_0_44 : (atRow 85).turn.window 0 0 0 1 6 44 = true := by decide +kernel

end Diffraction.Optics.Checks
