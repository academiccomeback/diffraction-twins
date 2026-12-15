import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem checked71 : (atRow 71).done = true :=
  by decide +kernel

theorem checked72 : (atRow 72).done = true :=
  by decide +kernel

theorem checked73 : (atRow 73).done = true :=
  by decide +kernel

theorem checked74 : (atRow 74).done = true :=
  by decide +kernel

theorem checked75 : (atRow 75).done = true :=
  by decide +kernel

theorem checked76 : (atRow 76).done = true :=
  by decide +kernel

theorem checked77 : (atRow 77).done = true :=
  by decide +kernel

end Diffraction.Optics.Checks
