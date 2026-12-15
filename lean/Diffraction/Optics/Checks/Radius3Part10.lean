import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem checked80 : (atRow 80).done = true :=
  by decide +kernel

theorem checked86 : (atRow 86).done = true :=
  by decide +kernel

theorem checked87 : (atRow 87).done = true :=
  by decide +kernel

theorem checked88 : (atRow 88).done = true :=
  by decide +kernel

theorem checked89 : (atRow 89).done = true :=
  by decide +kernel

theorem checked90 : (atRow 90).done = true :=
  by decide +kernel

theorem checked91 : (atRow 91).done = true :=
  by decide +kernel

end Diffraction.Optics.Checks
