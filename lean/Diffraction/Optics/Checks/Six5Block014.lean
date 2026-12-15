import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem six5_2_1_0_0 : (atRow 5).reflect.swap.slice 1 0 0 1 = true := by decide +kernel
theorem six5_2_1_1_0 : (atRow 5).reflect.swap.slice 1 1 0 30 = true := by decide +kernel
theorem six5_2_1_2_0 : (atRow 5).reflect.swap.slice 1 2 0 450 = true := by decide +kernel
theorem six5_2_1_2_450 : (atRow 5).reflect.swap.slice 1 2 450 900 = true := by decide +kernel
theorem six5_3_0_0_0 : (atRow 5).reflect.turn.slice 0 0 0 1 = true := by decide +kernel
theorem six5_3_0_1_0 : (atRow 5).reflect.turn.slice 0 1 0 30 = true := by decide +kernel
theorem six5_3_0_2_0 : (atRow 5).reflect.turn.slice 0 2 0 450 = true := by decide +kernel
theorem six5_3_0_2_450 : (atRow 5).reflect.turn.slice 0 2 450 900 = true := by decide +kernel

end Diffraction.Optics.Checks
