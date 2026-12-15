import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem six146_0_0_0_0 : (atRow 146).slice 0 0 0 1 = true := by decide +kernel
theorem six146_0_0_1_0 : (atRow 146).slice 0 1 0 11 = true := by decide +kernel
theorem six146_0_0_1_11 : (atRow 146).slice 0 1 11 20 = true := by decide +kernel
theorem six146_0_0_1_20 : (atRow 146).slice 0 1 20 36 = true := by decide +kernel
theorem six146_0_0_2_0 : (atRow 146).slice 0 2 0 254 = true := by decide +kernel
theorem six146_0_0_2_254 : (atRow 146).slice 0 2 254 330 = true := by decide +kernel
theorem six146_0_0_2_330 : (atRow 146).slice 0 2 330 401 = true := by decide +kernel
theorem six146_0_0_2_401 : (atRow 146).slice 0 2 401 471 = true := by decide +kernel

end Diffraction.Optics.Checks
