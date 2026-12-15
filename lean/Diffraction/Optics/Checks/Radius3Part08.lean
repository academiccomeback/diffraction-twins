import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem checked64 : (atRow 64).done = true :=
  by decide +kernel

theorem checked65 : (atRow 65).done = true :=
  by decide +kernel

theorem checked66 : (atRow 66).done = true :=
  by decide +kernel

theorem checked67 : (atRow 67).done = true :=
  by decide +kernel

theorem checked68 : (atRow 68).done = true :=
  by decide +kernel

theorem checked69 : (atRow 69).done = true :=
  by decide +kernel

theorem checked70 : (atRow 70).done = true :=
  by decide +kernel

end Diffraction.Optics.Checks
