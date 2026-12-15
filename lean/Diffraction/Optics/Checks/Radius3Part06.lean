import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem checked50 : (atRow 50).done = true :=
  by decide +kernel

theorem checked51 : (atRow 51).done = true :=
  by decide +kernel

theorem checked52 : (atRow 52).done = true :=
  by decide +kernel

theorem checked53 : (atRow 53).done = true :=
  by decide +kernel

theorem checked54 : (atRow 54).done = true :=
  by decide +kernel

theorem checked55 : (atRow 55).done = true :=
  by decide +kernel

theorem checked56 : (atRow 56).done = true :=
  by decide +kernel

end Diffraction.Optics.Checks
