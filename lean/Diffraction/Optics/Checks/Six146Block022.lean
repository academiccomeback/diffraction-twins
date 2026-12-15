import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem six146_2_0_2_0 : (atRow 146).reflect.slice 0 2 0 648 = true := by decide +kernel
theorem six146_2_0_2_648 : (atRow 146).reflect.slice 0 2 648 1296 = true := by decide +kernel
theorem six146_2_0_3_0 : (atRow 146).reflect.slice 0 3 0 108 = true := by decide +kernel
theorem six146_2_0_3_108 : (atRow 146).reflect.slice 0 3 108 216 = true := by decide +kernel
theorem six146_2_0_3_216 : (atRow 146).reflect.slice 0 3 216 324 = true := by decide +kernel
theorem six146_2_0_3_324 : (atRow 146).reflect.slice 0 3 324 432 = true := by decide +kernel
theorem six146_2_0_3_432 : (atRow 146).reflect.slice 0 3 432 540 = true := by decide +kernel
theorem six146_2_0_3_540 : (atRow 146).reflect.slice 0 3 540 648 = true := by decide +kernel

end Diffraction.Optics.Checks
