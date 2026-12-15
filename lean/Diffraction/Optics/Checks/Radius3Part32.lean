import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem checked247 : (atRow 247).done = true :=
  by decide +kernel

theorem checked248 : (atRow 248).done = true :=
  by decide +kernel

theorem checked249 : (atRow 249).done = true :=
  by decide +kernel

theorem checked250 : (atRow 250).done = true :=
  by decide +kernel

theorem checked251 : (atRow 251).done = true :=
  by decide +kernel

theorem checked252 : (atRow 252).done = true :=
  by decide +kernel

theorem checked253 : (atRow 253).done = true :=
  by decide +kernel

end Diffraction.Optics.Checks
