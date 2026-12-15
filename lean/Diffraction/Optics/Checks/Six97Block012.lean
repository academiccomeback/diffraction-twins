import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem six97_1_0_3_1080 : (atRow 97).turn.slice 0 3 1080 1188 = true := by decide +kernel
theorem six97_1_0_3_1188 : (atRow 97).turn.slice 0 3 1188 1296 = true := by decide +kernel
theorem six97_1_1_0_0 : (atRow 97).turn.swap.slice 1 0 0 1 = true := by decide +kernel
theorem six97_1_1_1_0 : (atRow 97).turn.swap.slice 1 1 0 36 = true := by decide +kernel
theorem six97_1_1_2_0 : (atRow 97).turn.swap.slice 1 2 0 648 = true := by decide +kernel
theorem six97_1_1_2_648 : (atRow 97).turn.swap.slice 1 2 648 1296 = true := by decide +kernel
theorem six97_2_0_0_0 : (atRow 97).reflect.slice 0 0 0 1 = true := by decide +kernel
theorem six97_2_0_1_0 : (atRow 97).reflect.slice 0 1 0 36 = true := by decide +kernel

end Diffraction.Optics.Checks
