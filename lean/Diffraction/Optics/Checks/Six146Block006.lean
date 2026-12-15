import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem six146_0_0_3_691 : (atRow 146).slice 0 3 691 696 = true := by decide +kernel
theorem six146_0_0_3_696 : (atRow 146).slice 0 3 696 699 = true := by decide +kernel
theorem six146_0_0_3_699 : (atRow 146).slice 0 3 699 701 = true := by decide +kernel
theorem six146_0_0_3_701 : (atRow 146).slice 0 3 701 726 = true := by decide +kernel
theorem six146_0_0_3_726 : (atRow 146).slice 0 3 726 731 = true := by decide +kernel
theorem six146_0_0_3_731 : (atRow 146).slice 0 3 731 734 = true := by decide +kernel
theorem six146_0_0_3_734 : (atRow 146).slice 0 3 734 737 = true := by decide +kernel
theorem six146_0_0_3_737 : (atRow 146).slice 0 3 737 739 = true := by decide +kernel

end Diffraction.Optics.Checks
