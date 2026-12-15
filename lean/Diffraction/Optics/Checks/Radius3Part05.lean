import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem checked43 : (atRow 43).done = true :=
  by decide +kernel

theorem checked44 : (atRow 44).done = true :=
  by decide +kernel

theorem checked45 : (atRow 45).done = true :=
  by decide +kernel

theorem checked46 : (atRow 46).done = true :=
  by decide +kernel

theorem checked47 : (atRow 47).done = true :=
  by decide +kernel

theorem checked48 : (atRow 48).done = true :=
  by decide +kernel

theorem checked49 : (atRow 49).done = true :=
  by decide +kernel

end Diffraction.Optics.Checks
