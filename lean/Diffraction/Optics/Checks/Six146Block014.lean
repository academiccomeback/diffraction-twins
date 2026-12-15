import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem six146_0_0_3_1063 : (atRow 146).slice 0 3 1063 1068 = true := by decide +kernel
theorem six146_0_0_3_1068 : (atRow 146).slice 0 3 1068 1071 = true := by decide +kernel
theorem six146_0_0_3_1071 : (atRow 146).slice 0 3 1071 1127 = true := by decide +kernel
theorem six146_0_0_3_1127 : (atRow 146).slice 0 3 1127 1211 = true := by decide +kernel
theorem six146_0_0_3_1211 : (atRow 146).slice 0 3 1211 1296 = true := by decide +kernel
theorem six146_0_1_0_0 : (atRow 146).swap.slice 1 0 0 1 = true := by decide +kernel
theorem six146_0_1_1_0 : (atRow 146).swap.slice 1 1 0 34 = true := by decide +kernel
theorem six146_0_1_1_34 : (atRow 146).swap.slice 1 1 34 36 = true := by decide +kernel

end Diffraction.Optics.Checks
