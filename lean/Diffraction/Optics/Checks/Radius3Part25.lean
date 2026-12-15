import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem checked198 : (atRow 198).done = true :=
  by decide +kernel

theorem checked199 : (atRow 199).done = true :=
  by decide +kernel

theorem checked200 : (atRow 200).done = true :=
  by decide +kernel

theorem checked201 : (atRow 201).done = true :=
  by decide +kernel

theorem checked202 : (atRow 202).done = true :=
  by decide +kernel

theorem checked203 : (atRow 203).done = true :=
  by decide +kernel

theorem checked204 : (atRow 204).done = true :=
  by decide +kernel

end Diffraction.Optics.Checks
