import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem six146_0_0_2_796 : (atRow 146).slice 0 2 796 829 = true := by decide +kernel
theorem six146_0_0_2_829 : (atRow 146).slice 0 2 829 839 = true := by decide +kernel
theorem six146_0_0_2_839 : (atRow 146).slice 0 2 839 867 = true := by decide +kernel
theorem six146_0_0_2_867 : (atRow 146).slice 0 2 867 905 = true := by decide +kernel
theorem six146_0_0_2_905 : (atRow 146).slice 0 2 905 941 = true := by decide +kernel
theorem six146_0_0_2_941 : (atRow 146).slice 0 2 941 972 = true := by decide +kernel
theorem six146_0_0_2_972 : (atRow 146).slice 0 2 972 998 = true := by decide +kernel
theorem six146_0_0_2_998 : (atRow 146).slice 0 2 998 1048 = true := by decide +kernel

end Diffraction.Optics.Checks
