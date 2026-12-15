import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem checked22 : (atRow 22).done = true :=
  by decide +kernel

theorem checked23 : (atRow 23).done = true :=
  by decide +kernel

theorem checked24 : (atRow 24).done = true :=
  by decide +kernel

theorem checked25 : (atRow 25).done = true :=
  by decide +kernel

theorem checked26 : (atRow 26).done = true :=
  by decide +kernel

theorem checked27 : (atRow 27).done = true :=
  by decide +kernel

theorem checked28 : (atRow 28).done = true :=
  by decide +kernel

end Diffraction.Optics.Checks
