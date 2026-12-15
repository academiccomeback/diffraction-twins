import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem checked137 : (atRow 137).done = true :=
  by decide +kernel

theorem checked138 : (atRow 138).done = true :=
  by decide +kernel

theorem checked139 : (atRow 139).done = true :=
  by decide +kernel

theorem checked140 : (atRow 140).done = true :=
  by decide +kernel

theorem checked141 : (atRow 141).done = true :=
  by decide +kernel

theorem checked142 : (atRow 142).done = true :=
  by decide +kernel

theorem checked143 : (atRow 143).done = true :=
  by decide +kernel

end Diffraction.Optics.Checks
