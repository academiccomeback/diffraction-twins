import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem six146_1_0_2_1189 : (atRow 146).turn.slice 0 2 1189 1206 = true := by decide +kernel
theorem six146_1_0_2_1206 : (atRow 146).turn.slice 0 2 1206 1263 = true := by decide +kernel
theorem six146_1_0_2_1263 : (atRow 146).turn.slice 0 2 1263 1296 = true := by decide +kernel
theorem six146_1_0_3_0 : (atRow 146).turn.slice 0 3 0 404 = true := by decide +kernel
theorem six146_1_0_3_404 : (atRow 146).turn.slice 0 3 404 548 = true := by decide +kernel
theorem six146_1_0_3_548 : (atRow 146).turn.slice 0 3 548 628 = true := by decide +kernel
theorem six146_1_0_3_628 : (atRow 146).turn.slice 0 3 628 700 = true := by decide +kernel
theorem six146_1_0_3_700 : (atRow 146).turn.slice 0 3 700 768 = true := by decide +kernel

end Diffraction.Optics.Checks
