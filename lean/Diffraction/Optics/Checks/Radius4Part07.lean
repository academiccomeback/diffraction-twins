import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

private theorem case258_0 : (atRow 258).pair = true := by decide +kernel
private theorem case258_1 : (atRow 258).turn.pair = true := by decide +kernel
private theorem case258_2 : (atRow 258).reflect.pair = true := by decide +kernel
private theorem case258_3 : (atRow 258).reflect.turn.pair = true := by decide +kernel

theorem checked258 : (atRow 258).done = true :=
  pairs_done case258_0 case258_1 case258_2 case258_3

end Diffraction.Optics.Checks
