import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem checked3 : (atRow 3).done = true :=
  by decide +kernel

theorem checked6 : (atRow 6).done = true :=
  by decide +kernel

theorem checked7 : (atRow 7).done = true :=
  by decide +kernel

theorem checked8 : (atRow 8).done = true :=
  by decide +kernel

theorem checked9 : (atRow 9).done = true :=
  by decide +kernel

theorem checked11 : (atRow 11).done = true :=
  by decide +kernel

theorem checked13 : (atRow 13).done = true :=
  by decide +kernel

end Diffraction.Optics.Checks
