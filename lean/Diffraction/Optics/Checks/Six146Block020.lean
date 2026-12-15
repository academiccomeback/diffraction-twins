import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem six146_1_0_3_1182 : (atRow 146).turn.slice 0 3 1182 1198 = true := by decide +kernel
theorem six146_1_0_3_1198 : (atRow 146).turn.slice 0 3 1198 1207 = true := by decide +kernel
theorem six146_1_0_3_1207 : (atRow 146).turn.slice 0 3 1207 1214 = true := by decide +kernel
theorem six146_1_0_3_1214 : (atRow 146).turn.slice 0 3 1214 1219 = true := by decide +kernel
theorem six146_1_0_3_1219 : (atRow 146).turn.slice 0 3 1219 1220 = true := by decide +kernel
theorem six146_1_0_3_1220 : (atRow 146).turn.slice 0 3 1220 1256 = true := by decide +kernel
theorem six146_1_0_3_1256 : (atRow 146).turn.slice 0 3 1256 1296 = true := by decide +kernel
theorem six146_1_1_0_0 : (atRow 146).turn.swap.slice 1 0 0 1 = true := by decide +kernel

end Diffraction.Optics.Checks
