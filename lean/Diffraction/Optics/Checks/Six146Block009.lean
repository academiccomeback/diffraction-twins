import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem six146_0_0_3_846 : (atRow 146).slice 0 3 846 848 = true := by decide +kernel
theorem six146_0_0_3_848 : (atRow 146).slice 0 3 848 849 = true := by decide +kernel
theorem six146_0_0_3_849 : (atRow 146).slice 0 3 849 850 = true := by decide +kernel
theorem six146_0_0_3_850 : (atRow 146).slice 0 3 850 871 = true := by decide +kernel
theorem six146_0_0_3_871 : (atRow 146).slice 0 3 871 876 = true := by decide +kernel
theorem six146_0_0_3_876 : (atRow 146).slice 0 3 876 879 = true := by decide +kernel
theorem six146_0_0_3_879 : (atRow 146).slice 0 3 879 881 = true := by decide +kernel
theorem six146_0_0_3_881 : (atRow 146).slice 0 3 881 883 = true := by decide +kernel

end Diffraction.Optics.Checks
