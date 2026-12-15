import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem checked116 : (atRow 116).done = true :=
  by decide +kernel

theorem checked117 : (atRow 117).done = true :=
  by decide +kernel

theorem checked118 : (atRow 118).done = true :=
  by decide +kernel

theorem checked119 : (atRow 119).done = true :=
  by decide +kernel

theorem checked120 : (atRow 120).done = true :=
  by decide +kernel

theorem checked121 : (atRow 121).done = true :=
  by decide +kernel

theorem checked122 : (atRow 122).done = true :=
  by decide +kernel

end Diffraction.Optics.Checks
