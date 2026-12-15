import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem checked29 : (atRow 29).done = true :=
  by decide +kernel

theorem checked30 : (atRow 30).done = true :=
  by decide +kernel

theorem checked31 : (atRow 31).done = true :=
  by decide +kernel

theorem checked32 : (atRow 32).done = true :=
  by decide +kernel

theorem checked33 : (atRow 33).done = true :=
  by decide +kernel

theorem checked34 : (atRow 34).done = true :=
  by decide +kernel

theorem checked35 : (atRow 35).done = true :=
  by decide +kernel

end Diffraction.Optics.Checks
