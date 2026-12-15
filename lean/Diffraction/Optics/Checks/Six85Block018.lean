import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem six85_1_0_0_0_61 : (atRow 85).turn.window 0 0 0 1 6 61 = true := by decide +kernel
theorem six85_1_0_0_0_62 : (atRow 85).turn.window 0 0 0 1 6 62 = true := by decide +kernel
theorem six85_1_0_0_0_63 : (atRow 85).turn.window 0 0 0 1 6 63 = true := by decide +kernel
theorem six85_1_0_1_0 : (atRow 85).turn.slice 0 1 0 36 = true := by decide +kernel
theorem six85_1_0_2_0 : (atRow 85).turn.slice 0 2 0 648 = true := by decide +kernel
theorem six85_1_0_2_648 : (atRow 85).turn.slice 0 2 648 1296 = true := by decide +kernel
theorem six85_1_0_3_0 : (atRow 85).turn.slice 0 3 0 108 = true := by decide +kernel
theorem six85_1_0_3_108 : (atRow 85).turn.slice 0 3 108 216 = true := by decide +kernel

end Diffraction.Optics.Checks
