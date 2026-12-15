import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem six146_1_0_2_541 : (atRow 146).turn.slice 0 2 541 660 = true := by decide +kernel
theorem six146_1_0_2_660 : (atRow 146).turn.slice 0 2 660 795 = true := by decide +kernel
theorem six146_1_0_2_795 : (atRow 146).turn.slice 0 2 795 884 = true := by decide +kernel
theorem six146_1_0_2_884 : (atRow 146).turn.slice 0 2 884 981 = true := by decide +kernel
theorem six146_1_0_2_981 : (atRow 146).turn.slice 0 2 981 1067 = true := by decide +kernel
theorem six146_1_0_2_1067 : (atRow 146).turn.slice 0 2 1067 1117 = true := by decide +kernel
theorem six146_1_0_2_1117 : (atRow 146).turn.slice 0 2 1117 1136 = true := by decide +kernel
theorem six146_1_0_2_1136 : (atRow 146).turn.slice 0 2 1136 1189 = true := by decide +kernel

end Diffraction.Optics.Checks
