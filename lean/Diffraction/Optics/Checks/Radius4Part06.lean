import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

private theorem case183_0 : (atRow 183).pair = true := by decide +kernel
private theorem case183_1 : (atRow 183).turn.pair = true := by decide +kernel
private theorem case183_2 : (atRow 183).reflect.pair = true := by decide +kernel
private theorem case183_3 : (atRow 183).reflect.turn.pair = true := by decide +kernel

theorem checked183 : (atRow 183).done = true :=
  pairs_done case183_0 case183_1 case183_2 case183_3

private theorem case257_0 : (atRow 257).pair = true := by decide +kernel
private theorem case257_1 : (atRow 257).turn.pair = true := by decide +kernel
private theorem case257_2 : (atRow 257).reflect.pair = true := by decide +kernel
private theorem case257_3 : (atRow 257).reflect.turn.pair = true := by decide +kernel

theorem checked257 : (atRow 257).done = true :=
  pairs_done case257_0 case257_1 case257_2 case257_3

end Diffraction.Optics.Checks
