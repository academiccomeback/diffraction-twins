import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem checked176 : (atRow 176).done = true :=
  by decide +kernel

theorem checked177 : (atRow 177).done = true :=
  by decide +kernel

theorem checked178 : (atRow 178).done = true :=
  by decide +kernel

theorem checked179 : (atRow 179).done = true :=
  by decide +kernel

theorem checked180 : (atRow 180).done = true :=
  by decide +kernel

theorem checked181 : (atRow 181).done = true :=
  by decide +kernel

theorem checked182 : (atRow 182).done = true :=
  by decide +kernel

end Diffraction.Optics.Checks
