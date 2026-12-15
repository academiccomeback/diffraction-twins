import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem checked240 : (atRow 240).done = true :=
  by decide +kernel

theorem checked241 : (atRow 241).done = true :=
  by decide +kernel

theorem checked242 : (atRow 242).done = true :=
  by decide +kernel

theorem checked243 : (atRow 243).done = true :=
  by decide +kernel

theorem checked244 : (atRow 244).done = true :=
  by decide +kernel

theorem checked245 : (atRow 245).done = true :=
  by decide +kernel

theorem checked246 : (atRow 246).done = true :=
  by decide +kernel

end Diffraction.Optics.Checks
