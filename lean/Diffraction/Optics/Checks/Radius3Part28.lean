import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem checked219 : (atRow 219).done = true :=
  by decide +kernel

theorem checked220 : (atRow 220).done = true :=
  by decide +kernel

theorem checked221 : (atRow 221).done = true :=
  by decide +kernel

theorem checked222 : (atRow 222).done = true :=
  by decide +kernel

theorem checked223 : (atRow 223).done = true :=
  by decide +kernel

theorem checked224 : (atRow 224).done = true :=
  by decide +kernel

theorem checked225 : (atRow 225).done = true :=
  by decide +kernel

end Diffraction.Optics.Checks
