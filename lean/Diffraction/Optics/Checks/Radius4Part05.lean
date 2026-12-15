import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

private theorem case98_0 : (atRow 98).pair = true := by decide +kernel
private theorem case98_1 : (atRow 98).turn.pair = true := by decide +kernel
private theorem case98_2 : (atRow 98).reflect.pair = true := by decide +kernel
private theorem case98_3 : (atRow 98).reflect.turn.pair = true := by decide +kernel

theorem checked98 : (atRow 98).done = true :=
  pairs_done case98_0 case98_1 case98_2 case98_3

private theorem case148_0 : (atRow 148).pair = true := by decide +kernel
private theorem case148_1 : (atRow 148).turn.pair = true := by decide +kernel
private theorem case148_2 : (atRow 148).reflect.pair = true := by decide +kernel
private theorem case148_3 : (atRow 148).reflect.turn.pair = true := by decide +kernel

theorem checked148 : (atRow 148).done = true :=
  pairs_done case148_0 case148_1 case148_2 case148_3

end Diffraction.Optics.Checks
