import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem checked109 : (atRow 109).done = true :=
  by decide +kernel

theorem checked110 : (atRow 110).done = true :=
  by decide +kernel

theorem checked111 : (atRow 111).done = true :=
  by decide +kernel

theorem checked112 : (atRow 112).done = true :=
  by decide +kernel

theorem checked113 : (atRow 113).done = true :=
  by decide +kernel

theorem checked114 : (atRow 114).done = true :=
  by decide +kernel

theorem checked115 : (atRow 115).done = true :=
  by decide +kernel

end Diffraction.Optics.Checks
