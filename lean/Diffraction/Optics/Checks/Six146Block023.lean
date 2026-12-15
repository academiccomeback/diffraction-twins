import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem six146_2_0_3_648 : (atRow 146).reflect.slice 0 3 648 756 = true := by decide +kernel
theorem six146_2_0_3_756 : (atRow 146).reflect.slice 0 3 756 864 = true := by decide +kernel
theorem six146_2_0_3_864 : (atRow 146).reflect.slice 0 3 864 972 = true := by decide +kernel
theorem six146_2_0_3_972 : (atRow 146).reflect.slice 0 3 972 1080 = true := by decide +kernel
theorem six146_2_0_3_1080 : (atRow 146).reflect.slice 0 3 1080 1188 = true := by decide +kernel
theorem six146_2_0_3_1188 : (atRow 146).reflect.slice 0 3 1188 1296 = true := by decide +kernel
theorem six146_2_1_0_0 : (atRow 146).reflect.swap.slice 1 0 0 1 = true := by decide +kernel
theorem six146_2_1_1_0 : (atRow 146).reflect.swap.slice 1 1 0 36 = true := by decide +kernel

end Diffraction.Optics.Checks
