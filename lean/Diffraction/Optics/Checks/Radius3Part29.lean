import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem checked226 : (atRow 226).done = true :=
  by decide +kernel

theorem checked227 : (atRow 227).done = true :=
  by decide +kernel

theorem checked228 : (atRow 228).done = true :=
  by decide +kernel

theorem checked229 : (atRow 229).done = true :=
  by decide +kernel

theorem checked230 : (atRow 230).done = true :=
  by decide +kernel

theorem checked231 : (atRow 231).done = true :=
  by decide +kernel

theorem checked232 : (atRow 232).done = true :=
  by decide +kernel

end Diffraction.Optics.Checks
