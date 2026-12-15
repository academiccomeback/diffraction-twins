import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem checked162 : (atRow 162).done = true :=
  by decide +kernel

theorem checked163 : (atRow 163).done = true :=
  by decide +kernel

theorem checked164 : (atRow 164).done = true :=
  by decide +kernel

theorem checked165 : (atRow 165).done = true :=
  by decide +kernel

theorem checked166 : (atRow 166).done = true :=
  by decide +kernel

theorem checked167 : (atRow 167).done = true :=
  by decide +kernel

theorem checked168 : (atRow 168).done = true :=
  by decide +kernel

end Diffraction.Optics.Checks
