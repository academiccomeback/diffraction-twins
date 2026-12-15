import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

private theorem case78_0 : (atRow 78).pair = true := by decide +kernel
private theorem case78_1 : (atRow 78).turn.pair = true := by decide +kernel
private theorem case78_2 : (atRow 78).reflect.pair = true := by decide +kernel
private theorem case78_3 : (atRow 78).reflect.turn.pair = true := by decide +kernel

theorem checked78 : (atRow 78).done = true :=
  pairs_done case78_0 case78_1 case78_2 case78_3

private theorem case79_0 : (atRow 79).pair = true := by decide +kernel
private theorem case79_1 : (atRow 79).turn.pair = true := by decide +kernel
private theorem case79_2 : (atRow 79).reflect.pair = true := by decide +kernel
private theorem case79_3 : (atRow 79).reflect.turn.pair = true := by decide +kernel

theorem checked79 : (atRow 79).done = true :=
  pairs_done case79_0 case79_1 case79_2 case79_3

end Diffraction.Optics.Checks
