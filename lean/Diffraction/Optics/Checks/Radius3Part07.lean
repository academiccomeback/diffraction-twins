import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem checked57 : (atRow 57).done = true :=
  by decide +kernel

theorem checked58 : (atRow 58).done = true :=
  by decide +kernel

theorem checked59 : (atRow 59).done = true :=
  by decide +kernel

theorem checked60 : (atRow 60).done = true :=
  by decide +kernel

theorem checked61 : (atRow 61).done = true :=
  by decide +kernel

theorem checked62 : (atRow 62).done = true :=
  by decide +kernel

theorem checked63 : (atRow 63).done = true :=
  by decide +kernel

end Diffraction.Optics.Checks
