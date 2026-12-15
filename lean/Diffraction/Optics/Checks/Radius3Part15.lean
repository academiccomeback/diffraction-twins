import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem checked123 : (atRow 123).done = true :=
  by decide +kernel

theorem checked124 : (atRow 124).done = true :=
  by decide +kernel

theorem checked125 : (atRow 125).done = true :=
  by decide +kernel

theorem checked126 : (atRow 126).done = true :=
  by decide +kernel

theorem checked127 : (atRow 127).done = true :=
  by decide +kernel

theorem checked128 : (atRow 128).done = true :=
  by decide +kernel

theorem checked129 : (atRow 129).done = true :=
  by decide +kernel

end Diffraction.Optics.Checks
