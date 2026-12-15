import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem checked102 : (atRow 102).done = true :=
  by decide +kernel

theorem checked103 : (atRow 103).done = true :=
  by decide +kernel

theorem checked104 : (atRow 104).done = true :=
  by decide +kernel

theorem checked105 : (atRow 105).done = true :=
  by decide +kernel

theorem checked106 : (atRow 106).done = true :=
  by decide +kernel

theorem checked107 : (atRow 107).done = true :=
  by decide +kernel

theorem checked108 : (atRow 108).done = true :=
  by decide +kernel

end Diffraction.Optics.Checks
