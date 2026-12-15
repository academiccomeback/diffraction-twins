import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem checked169 : (atRow 169).done = true :=
  by decide +kernel

theorem checked170 : (atRow 170).done = true :=
  by decide +kernel

theorem checked171 : (atRow 171).done = true :=
  by decide +kernel

theorem checked172 : (atRow 172).done = true :=
  by decide +kernel

theorem checked173 : (atRow 173).done = true :=
  by decide +kernel

theorem checked174 : (atRow 174).done = true :=
  by decide +kernel

theorem checked175 : (atRow 175).done = true :=
  by decide +kernel

end Diffraction.Optics.Checks
