import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem checked233 : (atRow 233).done = true :=
  by decide +kernel

theorem checked234 : (atRow 234).done = true :=
  by decide +kernel

theorem checked235 : (atRow 235).done = true :=
  by decide +kernel

theorem checked236 : (atRow 236).done = true :=
  by decide +kernel

theorem checked237 : (atRow 237).done = true :=
  by decide +kernel

theorem checked238 : (atRow 238).done = true :=
  by decide +kernel

theorem checked239 : (atRow 239).done = true :=
  by decide +kernel

end Diffraction.Optics.Checks
