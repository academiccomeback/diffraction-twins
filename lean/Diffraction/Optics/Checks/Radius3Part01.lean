import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem checked14 : (atRow 14).done = true :=
  by decide +kernel

theorem checked15 : (atRow 15).done = true :=
  by decide +kernel

theorem checked17 : (atRow 17).done = true :=
  by decide +kernel

theorem checked18 : (atRow 18).done = true :=
  by decide +kernel

theorem checked19 : (atRow 19).done = true :=
  by decide +kernel

theorem checked20 : (atRow 20).done = true :=
  by decide +kernel

theorem checked21 : (atRow 21).done = true :=
  by decide +kernel

end Diffraction.Optics.Checks
