import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem six146_0_0_2_471 : (atRow 146).slice 0 2 471 515 = true := by decide +kernel
theorem six146_0_0_2_515 : (atRow 146).slice 0 2 515 586 = true := by decide +kernel
theorem six146_0_0_2_586 : (atRow 146).slice 0 2 586 620 = true := by decide +kernel
theorem six146_0_0_2_620 : (atRow 146).slice 0 2 620 628 = true := by decide +kernel
theorem six146_0_0_2_628 : (atRow 146).slice 0 2 628 684 = true := by decide +kernel
theorem six146_0_0_2_684 : (atRow 146).slice 0 2 684 722 = true := by decide +kernel
theorem six146_0_0_2_722 : (atRow 146).slice 0 2 722 761 = true := by decide +kernel
theorem six146_0_0_2_761 : (atRow 146).slice 0 2 761 796 = true := by decide +kernel

end Diffraction.Optics.Checks
