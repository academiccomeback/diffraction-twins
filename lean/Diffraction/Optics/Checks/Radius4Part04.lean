import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

private theorem case84_0 : (atRow 84).pair = true := by decide +kernel
private theorem case84_1 : (atRow 84).turn.pair = true := by decide +kernel
private theorem case84_2 : (atRow 84).reflect.pair = true := by decide +kernel
private theorem case84_3 : (atRow 84).reflect.turn.pair = true := by decide +kernel

theorem checked84 : (atRow 84).done = true :=
  pairs_done case84_0 case84_1 case84_2 case84_3

private theorem case96_0 : (atRow 96).pair = true := by decide +kernel
private theorem case96_1 : (atRow 96).turn.pair = true := by decide +kernel
private theorem case96_2 : (atRow 96).reflect.pair = true := by decide +kernel
private theorem case96_3 : (atRow 96).reflect.turn.pair = true := by decide +kernel

theorem checked96 : (atRow 96).done = true :=
  pairs_done case96_0 case96_1 case96_2 case96_3

end Diffraction.Optics.Checks
