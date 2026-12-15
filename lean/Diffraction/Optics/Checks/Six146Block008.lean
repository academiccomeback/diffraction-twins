import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem six146_0_0_3_806 : (atRow 146).slice 0 3 806 809 = true := by decide +kernel
theorem six146_0_0_3_809 : (atRow 146).slice 0 3 809 812 = true := by decide +kernel
theorem six146_0_0_3_812 : (atRow 146).slice 0 3 812 833 = true := by decide +kernel
theorem six146_0_0_3_833 : (atRow 146).slice 0 3 833 838 = true := by decide +kernel
theorem six146_0_0_3_838 : (atRow 146).slice 0 3 838 840 = true := by decide +kernel
theorem six146_0_0_3_840 : (atRow 146).slice 0 3 840 843 = true := by decide +kernel
theorem six146_0_0_3_843 : (atRow 146).slice 0 3 843 845 = true := by decide +kernel
theorem six146_0_0_3_845 : (atRow 146).slice 0 3 845 846 = true := by decide +kernel

end Diffraction.Optics.Checks
