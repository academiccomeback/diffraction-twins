import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem six146_2_1_2_0 : (atRow 146).reflect.swap.slice 1 2 0 648 = true := by decide +kernel
theorem six146_2_1_2_648 : (atRow 146).reflect.swap.slice 1 2 648 1296 = true := by decide +kernel
theorem six146_3_0_0_0 : (atRow 146).reflect.turn.slice 0 0 0 1 = true := by decide +kernel
theorem six146_3_0_1_0 : (atRow 146).reflect.turn.slice 0 1 0 36 = true := by decide +kernel
theorem six146_3_0_2_0 : (atRow 146).reflect.turn.slice 0 2 0 648 = true := by decide +kernel
theorem six146_3_0_2_648 : (atRow 146).reflect.turn.slice 0 2 648 1296 = true := by decide +kernel
theorem six146_3_0_3_0 : (atRow 146).reflect.turn.slice 0 3 0 108 = true := by decide +kernel
theorem six146_3_0_3_108 : (atRow 146).reflect.turn.slice 0 3 108 216 = true := by decide +kernel

end Diffraction.Optics.Checks
