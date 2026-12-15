import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

private theorem case12_0 : (atRow 12).pair = true := by decide +kernel
private theorem case12_1 : (atRow 12).turn.pair = true := by decide +kernel
private theorem case12_2 : (atRow 12).reflect.pair = true := by decide +kernel
private theorem case12_3 : (atRow 12).reflect.turn.pair = true := by decide +kernel

theorem checked12 : (atRow 12).done = true :=
  pairs_done case12_0 case12_1 case12_2 case12_3

private theorem case16_0 : (atRow 16).pair = true := by decide +kernel
private theorem case16_1 : (atRow 16).turn.pair = true := by decide +kernel
private theorem case16_2 : (atRow 16).reflect.pair = true := by decide +kernel
private theorem case16_3 : (atRow 16).reflect.turn.pair = true := by decide +kernel

theorem checked16 : (atRow 16).done = true :=
  pairs_done case16_0 case16_1 case16_2 case16_3

end Diffraction.Optics.Checks
