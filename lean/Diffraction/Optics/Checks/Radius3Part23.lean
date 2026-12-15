import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem checked184 : (atRow 184).done = true :=
  by decide +kernel

theorem checked185 : (atRow 185).done = true :=
  by decide +kernel

theorem checked186 : (atRow 186).done = true :=
  by decide +kernel

theorem checked187 : (atRow 187).done = true :=
  by decide +kernel

theorem checked188 : (atRow 188).done = true :=
  by decide +kernel

theorem checked189 : (atRow 189).done = true :=
  by decide +kernel

theorem checked190 : (atRow 190).done = true :=
  by decide +kernel

end Diffraction.Optics.Checks
