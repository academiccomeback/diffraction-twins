import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem checked36 : (atRow 36).done = true :=
  by decide +kernel

theorem checked37 : (atRow 37).done = true :=
  by decide +kernel

theorem checked38 : (atRow 38).done = true :=
  by decide +kernel

theorem checked39 : (atRow 39).done = true :=
  by decide +kernel

theorem checked40 : (atRow 40).done = true :=
  by decide +kernel

theorem checked41 : (atRow 41).done = true :=
  by decide +kernel

theorem checked42 : (atRow 42).done = true :=
  by decide +kernel

end Diffraction.Optics.Checks
