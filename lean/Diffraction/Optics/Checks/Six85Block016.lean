import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem six85_1_0_0_0_45 : (atRow 85).turn.window 0 0 0 1 6 45 = true := by decide +kernel
theorem six85_1_0_0_0_46 : (atRow 85).turn.window 0 0 0 1 6 46 = true := by decide +kernel
theorem six85_1_0_0_0_47 : (atRow 85).turn.window 0 0 0 1 6 47 = true := by decide +kernel
theorem six85_1_0_0_0_48 : (atRow 85).turn.window 0 0 0 1 6 48 = true := by decide +kernel
theorem six85_1_0_0_0_49 : (atRow 85).turn.window 0 0 0 1 6 49 = true := by decide +kernel
theorem six85_1_0_0_0_50 : (atRow 85).turn.window 0 0 0 1 6 50 = true := by decide +kernel
theorem six85_1_0_0_0_51 : (atRow 85).turn.window 0 0 0 1 6 51 = true := by decide +kernel
theorem six85_1_0_0_0_52 : (atRow 85).turn.window 0 0 0 1 6 52 = true := by decide +kernel

end Diffraction.Optics.Checks
