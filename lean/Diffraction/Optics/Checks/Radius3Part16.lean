import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem checked130 : (atRow 130).done = true :=
  by decide +kernel

theorem checked131 : (atRow 131).done = true :=
  by decide +kernel

theorem checked132 : (atRow 132).done = true :=
  by decide +kernel

theorem checked133 : (atRow 133).done = true :=
  by decide +kernel

theorem checked134 : (atRow 134).done = true :=
  by decide +kernel

theorem checked135 : (atRow 135).done = true :=
  by decide +kernel

theorem checked136 : (atRow 136).done = true :=
  by decide +kernel

end Diffraction.Optics.Checks
