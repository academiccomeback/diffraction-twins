import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem checked144 : (atRow 144).done = true :=
  by decide +kernel

theorem checked145 : (atRow 145).done = true :=
  by decide +kernel

theorem checked147 : (atRow 147).done = true :=
  by decide +kernel

theorem checked151 : (atRow 151).done = true :=
  by decide +kernel

theorem checked152 : (atRow 152).done = true :=
  by decide +kernel

theorem checked153 : (atRow 153).done = true :=
  by decide +kernel

theorem checked154 : (atRow 154).done = true :=
  by decide +kernel

end Diffraction.Optics.Checks
