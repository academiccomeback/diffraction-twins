import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem six5_3_0_3_0 : (atRow 5).reflect.turn.slice 0 3 0 90 = true := by decide +kernel
theorem six5_3_0_3_90 : (atRow 5).reflect.turn.slice 0 3 90 180 = true := by decide +kernel
theorem six5_3_0_3_180 : (atRow 5).reflect.turn.slice 0 3 180 270 = true := by decide +kernel
theorem six5_3_0_3_270 : (atRow 5).reflect.turn.slice 0 3 270 360 = true := by decide +kernel
theorem six5_3_0_3_360 : (atRow 5).reflect.turn.slice 0 3 360 450 = true := by decide +kernel
theorem six5_3_0_3_450 : (atRow 5).reflect.turn.slice 0 3 450 540 = true := by decide +kernel
theorem six5_3_0_3_540 : (atRow 5).reflect.turn.slice 0 3 540 630 = true := by decide +kernel
theorem six5_3_0_3_630 : (atRow 5).reflect.turn.slice 0 3 630 720 = true := by decide +kernel

end Diffraction.Optics.Checks
