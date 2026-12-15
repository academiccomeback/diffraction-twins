import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

private theorem case4_0 : (atRow 4).pair = true := by decide +kernel
private theorem case4_1 : (atRow 4).turn.pair = true := by decide +kernel
private theorem case4_2 : (atRow 4).reflect.pair = true := by decide +kernel
private theorem case4_3 : (atRow 4).reflect.turn.pair = true := by decide +kernel

theorem checked4 : (atRow 4).done = true :=
  pairs_done case4_0 case4_1 case4_2 case4_3

private theorem case10_0 : (atRow 10).pair = true := by decide +kernel
private theorem case10_1 : (atRow 10).turn.pair = true := by decide +kernel
private theorem case10_2 : (atRow 10).reflect.pair = true := by decide +kernel
private theorem case10_3 : (atRow 10).reflect.turn.pair = true := by decide +kernel

theorem checked10 : (atRow 10).done = true :=
  pairs_done case10_0 case10_1 case10_2 case10_3

end Diffraction.Optics.Checks
