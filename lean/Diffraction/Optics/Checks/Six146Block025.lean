import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem six146_3_0_3_216 : (atRow 146).reflect.turn.slice 0 3 216 324 = true := by decide +kernel
theorem six146_3_0_3_324 : (atRow 146).reflect.turn.slice 0 3 324 432 = true := by decide +kernel
theorem six146_3_0_3_432 : (atRow 146).reflect.turn.slice 0 3 432 540 = true := by decide +kernel
theorem six146_3_0_3_540 : (atRow 146).reflect.turn.slice 0 3 540 648 = true := by decide +kernel
theorem six146_3_0_3_648 : (atRow 146).reflect.turn.slice 0 3 648 756 = true := by decide +kernel
theorem six146_3_0_3_756 : (atRow 146).reflect.turn.slice 0 3 756 864 = true := by decide +kernel
theorem six146_3_0_3_864 : (atRow 146).reflect.turn.slice 0 3 864 972 = true := by decide +kernel
theorem six146_3_0_3_972 : (atRow 146).reflect.turn.slice 0 3 972 1080 = true := by decide +kernel

end Diffraction.Optics.Checks
