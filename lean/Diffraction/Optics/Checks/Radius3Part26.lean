import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem checked205 : (atRow 205).done = true :=
  by decide +kernel

theorem checked206 : (atRow 206).done = true :=
  by decide +kernel

theorem checked207 : (atRow 207).done = true :=
  by decide +kernel

theorem checked208 : (atRow 208).done = true :=
  by decide +kernel

theorem checked209 : (atRow 209).done = true :=
  by decide +kernel

theorem checked210 : (atRow 210).done = true :=
  by decide +kernel

theorem checked211 : (atRow 211).done = true :=
  by decide +kernel

end Diffraction.Optics.Checks
