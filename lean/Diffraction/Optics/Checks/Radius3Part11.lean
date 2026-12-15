import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem checked92 : (atRow 92).done = true :=
  by decide +kernel

theorem checked93 : (atRow 93).done = true :=
  by decide +kernel

theorem checked94 : (atRow 94).done = true :=
  by decide +kernel

theorem checked95 : (atRow 95).done = true :=
  by decide +kernel

theorem checked99 : (atRow 99).done = true :=
  by decide +kernel

theorem checked100 : (atRow 100).done = true :=
  by decide +kernel

theorem checked101 : (atRow 101).done = true :=
  by decide +kernel

end Diffraction.Optics.Checks
