import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem six146_1_0_3_768 : (atRow 146).turn.slice 0 3 768 810 = true := by decide +kernel
theorem six146_1_0_3_810 : (atRow 146).turn.slice 0 3 810 850 = true := by decide +kernel
theorem six146_1_0_3_850 : (atRow 146).turn.slice 0 3 850 887 = true := by decide +kernel
theorem six146_1_0_3_887 : (atRow 146).turn.slice 0 3 887 939 = true := by decide +kernel
theorem six146_1_0_3_939 : (atRow 146).turn.slice 0 3 939 957 = true := by decide +kernel
theorem six146_1_0_3_957 : (atRow 146).turn.slice 0 3 957 990 = true := by decide +kernel
theorem six146_1_0_3_990 : (atRow 146).turn.slice 0 3 990 1023 = true := by decide +kernel
theorem six146_1_0_3_1023 : (atRow 146).turn.slice 0 3 1023 1052 = true := by decide +kernel

end Diffraction.Optics.Checks
