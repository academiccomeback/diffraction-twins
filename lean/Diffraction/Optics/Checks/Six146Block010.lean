import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem six146_0_0_3_883 : (atRow 146).slice 0 3 883 885 = true := by decide +kernel
theorem six146_0_0_3_885 : (atRow 146).slice 0 3 885 887 = true := by decide +kernel
theorem six146_0_0_3_887 : (atRow 146).slice 0 3 887 907 = true := by decide +kernel
theorem six146_0_0_3_907 : (atRow 146).slice 0 3 907 912 = true := by decide +kernel
theorem six146_0_0_3_912 : (atRow 146).slice 0 3 912 915 = true := by decide +kernel
theorem six146_0_0_3_915 : (atRow 146).slice 0 3 915 918 = true := by decide +kernel
theorem six146_0_0_3_918 : (atRow 146).slice 0 3 918 920 = true := by decide +kernel
theorem six146_0_0_3_920 : (atRow 146).slice 0 3 920 922 = true := by decide +kernel

end Diffraction.Optics.Checks
