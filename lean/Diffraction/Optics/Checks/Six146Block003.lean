import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem six146_0_0_2_1048 : (atRow 146).slice 0 2 1048 1199 = true := by decide +kernel
theorem six146_0_0_2_1199 : (atRow 146).slice 0 2 1199 1296 = true := by decide +kernel
theorem six146_0_0_3_0 : (atRow 146).slice 0 3 0 291 = true := by decide +kernel
theorem six146_0_0_3_291 : (atRow 146).slice 0 3 291 332 = true := by decide +kernel
theorem six146_0_0_3_332 : (atRow 146).slice 0 3 332 400 = true := by decide +kernel
theorem six146_0_0_3_400 : (atRow 146).slice 0 3 400 405 = true := by decide +kernel
theorem six146_0_0_3_405 : (atRow 146).slice 0 3 405 440 = true := by decide +kernel
theorem six146_0_0_3_440 : (atRow 146).slice 0 3 440 473 = true := by decide +kernel

end Diffraction.Optics.Checks
