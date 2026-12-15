import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem six146_0_0_3_1012 : (atRow 146).slice 0 3 1012 1021 = true := by decide +kernel
theorem six146_0_0_3_1021 : (atRow 146).slice 0 3 1021 1025 = true := by decide +kernel
theorem six146_0_0_3_1025 : (atRow 146).slice 0 3 1025 1028 = true := by decide +kernel
theorem six146_0_0_3_1028 : (atRow 146).slice 0 3 1028 1031 = true := by decide +kernel
theorem six146_0_0_3_1031 : (atRow 146).slice 0 3 1031 1033 = true := by decide +kernel
theorem six146_0_0_3_1033 : (atRow 146).slice 0 3 1033 1035 = true := by decide +kernel
theorem six146_0_0_3_1035 : (atRow 146).slice 0 3 1035 1056 = true := by decide +kernel
theorem six146_0_0_3_1056 : (atRow 146).slice 0 3 1056 1063 = true := by decide +kernel

end Diffraction.Optics.Checks
