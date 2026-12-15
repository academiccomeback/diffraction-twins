import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

private theorem case81_0 : (atRow 81).pair = true := by decide +kernel
private theorem case81_1 : (atRow 81).turn.pair = true := by decide +kernel
private theorem case81_2 : (atRow 81).reflect.pair = true := by decide +kernel
private theorem case81_3 : (atRow 81).reflect.turn.pair = true := by decide +kernel

theorem checked81 : (atRow 81).done = true :=
  pairs_done case81_0 case81_1 case81_2 case81_3

private theorem case83_0 : (atRow 83).pair = true := by decide +kernel
private theorem case83_1 : (atRow 83).turn.pair = true := by decide +kernel
private theorem case83_2 : (atRow 83).reflect.pair = true := by decide +kernel
private theorem case83_3 : (atRow 83).reflect.turn.pair = true := by decide +kernel

theorem checked83 : (atRow 83).done = true :=
  pairs_done case83_0 case83_1 case83_2 case83_3

end Diffraction.Optics.Checks
