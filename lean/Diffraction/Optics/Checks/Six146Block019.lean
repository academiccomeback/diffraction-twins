import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem six146_1_0_3_1052 : (atRow 146).turn.slice 0 3 1052 1070 = true := by decide +kernel
theorem six146_1_0_3_1070 : (atRow 146).turn.slice 0 3 1070 1100 = true := by decide +kernel
theorem six146_1_0_3_1100 : (atRow 146).turn.slice 0 3 1100 1120 = true := by decide +kernel
theorem six146_1_0_3_1120 : (atRow 146).turn.slice 0 3 1120 1130 = true := by decide +kernel
theorem six146_1_0_3_1130 : (atRow 146).turn.slice 0 3 1130 1138 = true := by decide +kernel
theorem six146_1_0_3_1138 : (atRow 146).turn.slice 0 3 1138 1145 = true := by decide +kernel
theorem six146_1_0_3_1145 : (atRow 146).turn.slice 0 3 1145 1171 = true := by decide +kernel
theorem six146_1_0_3_1171 : (atRow 146).turn.slice 0 3 1171 1182 = true := by decide +kernel

end Diffraction.Optics.Checks
