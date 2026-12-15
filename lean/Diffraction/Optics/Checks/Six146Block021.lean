import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem six146_1_1_1_0 : (atRow 146).turn.swap.slice 1 1 0 31 = true := by decide +kernel
theorem six146_1_1_1_31 : (atRow 146).turn.swap.slice 1 1 31 36 = true := by decide +kernel
theorem six146_1_1_2_0 : (atRow 146).turn.swap.slice 1 2 0 829 = true := by decide +kernel
theorem six146_1_1_2_829 : (atRow 146).turn.swap.slice 1 2 829 1144 = true := by decide +kernel
theorem six146_1_1_2_1144 : (atRow 146).turn.swap.slice 1 2 1144 1291 = true := by decide +kernel
theorem six146_1_1_2_1291 : (atRow 146).turn.swap.slice 1 2 1291 1296 = true := by decide +kernel
theorem six146_2_0_0_0 : (atRow 146).reflect.slice 0 0 0 1 = true := by decide +kernel
theorem six146_2_0_1_0 : (atRow 146).reflect.slice 0 1 0 36 = true := by decide +kernel

end Diffraction.Optics.Checks
