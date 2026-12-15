import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem checked254 : (atRow 254).done = true :=
  by decide +kernel

theorem checked255 : (atRow 255).done = true :=
  by decide +kernel

theorem checked256 : (atRow 256).done = true :=
  by decide +kernel

theorem checked259 : (atRow 259).done = true :=
  by decide +kernel

theorem checked260 : (atRow 260).done = true :=
  by decide +kernel

theorem checked261 : (atRow 261).done = true :=
  by decide +kernel

theorem checked262 : (atRow 262).done = true :=
  by decide +kernel

end Diffraction.Optics.Checks
