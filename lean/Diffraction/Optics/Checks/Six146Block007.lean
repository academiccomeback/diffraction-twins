import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem six146_0_0_3_739 : (atRow 146).slice 0 3 739 764 = true := by decide +kernel
theorem six146_0_0_3_764 : (atRow 146).slice 0 3 764 768 = true := by decide +kernel
theorem six146_0_0_3_768 : (atRow 146).slice 0 3 768 771 = true := by decide +kernel
theorem six146_0_0_3_771 : (atRow 146).slice 0 3 771 773 = true := by decide +kernel
theorem six146_0_0_3_773 : (atRow 146).slice 0 3 773 775 = true := by decide +kernel
theorem six146_0_0_3_775 : (atRow 146).slice 0 3 775 796 = true := by decide +kernel
theorem six146_0_0_3_796 : (atRow 146).slice 0 3 796 803 = true := by decide +kernel
theorem six146_0_0_3_803 : (atRow 146).slice 0 3 803 806 = true := by decide +kernel

end Diffraction.Optics.Checks
