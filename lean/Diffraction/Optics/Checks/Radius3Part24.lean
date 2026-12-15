import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem checked191 : (atRow 191).done = true :=
  by decide +kernel

theorem checked192 : (atRow 192).done = true :=
  by decide +kernel

theorem checked193 : (atRow 193).done = true :=
  by decide +kernel

theorem checked194 : (atRow 194).done = true :=
  by decide +kernel

theorem checked195 : (atRow 195).done = true :=
  by decide +kernel

theorem checked196 : (atRow 196).done = true :=
  by decide +kernel

theorem checked197 : (atRow 197).done = true :=
  by decide +kernel

end Diffraction.Optics.Checks
