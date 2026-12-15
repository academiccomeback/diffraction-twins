import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem checked155 : (atRow 155).done = true :=
  by decide +kernel

theorem checked156 : (atRow 156).done = true :=
  by decide +kernel

theorem checked157 : (atRow 157).done = true :=
  by decide +kernel

theorem checked158 : (atRow 158).done = true :=
  by decide +kernel

theorem checked159 : (atRow 159).done = true :=
  by decide +kernel

theorem checked160 : (atRow 160).done = true :=
  by decide +kernel

theorem checked161 : (atRow 161).done = true :=
  by decide +kernel

end Diffraction.Optics.Checks
