import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem checked212 : (atRow 212).done = true :=
  by decide +kernel

theorem checked213 : (atRow 213).done = true :=
  by decide +kernel

theorem checked214 : (atRow 214).done = true :=
  by decide +kernel

theorem checked215 : (atRow 215).done = true :=
  by decide +kernel

theorem checked216 : (atRow 216).done = true :=
  by decide +kernel

theorem checked217 : (atRow 217).done = true :=
  by decide +kernel

theorem checked218 : (atRow 218).done = true :=
  by decide +kernel

end Diffraction.Optics.Checks
