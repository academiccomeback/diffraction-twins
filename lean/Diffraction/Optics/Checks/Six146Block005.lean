import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem six146_0_0_3_590 : (atRow 146).slice 0 3 590 618 = true := by decide +kernel
theorem six146_0_0_3_618 : (atRow 146).slice 0 3 618 623 = true := by decide +kernel
theorem six146_0_0_3_623 : (atRow 146).slice 0 3 623 625 = true := by decide +kernel
theorem six146_0_0_3_625 : (atRow 146).slice 0 3 625 628 = true := by decide +kernel
theorem six146_0_0_3_628 : (atRow 146).slice 0 3 628 656 = true := by decide +kernel
theorem six146_0_0_3_656 : (atRow 146).slice 0 3 656 661 = true := by decide +kernel
theorem six146_0_0_3_661 : (atRow 146).slice 0 3 661 664 = true := by decide +kernel
theorem six146_0_0_3_664 : (atRow 146).slice 0 3 664 691 = true := by decide +kernel

end Diffraction.Optics.Checks
