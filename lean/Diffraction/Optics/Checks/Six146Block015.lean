import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem six146_0_1_2_0 : (atRow 146).swap.slice 1 2 0 702 = true := by decide +kernel
theorem six146_0_1_2_702 : (atRow 146).swap.slice 1 2 702 1026 = true := by decide +kernel
theorem six146_0_1_2_1026 : (atRow 146).swap.slice 1 2 1026 1296 = true := by decide +kernel
theorem six146_1_0_0_0 : (atRow 146).turn.slice 0 0 0 1 = true := by decide +kernel
theorem six146_1_0_1_0 : (atRow 146).turn.slice 0 1 0 33 = true := by decide +kernel
theorem six146_1_0_1_33 : (atRow 146).turn.slice 0 1 33 36 = true := by decide +kernel
theorem six146_1_0_2_0 : (atRow 146).turn.slice 0 2 0 363 = true := by decide +kernel
theorem six146_1_0_2_363 : (atRow 146).turn.slice 0 2 363 541 = true := by decide +kernel

end Diffraction.Optics.Checks
