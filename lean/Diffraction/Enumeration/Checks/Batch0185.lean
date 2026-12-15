import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (10, 3, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block1430_2_3 : evaluate ⟨10,3,2⟩ ⟨9,2,1⟩ plan1430 2 3 = true := by decide +kernel
theorem block1455_0_0 : evaluate ⟨10,3,2⟩ ⟨5,3,1⟩ plan1455 0 0 = true := by decide +kernel
theorem block1473_0_0 : evaluate ⟨10,3,2⟩ ⟨7,1,2⟩ plan1473 0 0 = true := by decide +kernel
theorem block1586_0_0 : evaluate ⟨10,3,2⟩ ⟨8,1,2⟩ plan1586 0 0 = true := by decide +kernel
theorem block1590_0_0 : evaluate ⟨10,3,2⟩ ⟨4,3,1⟩ plan1590 0 0 = true := by decide +kernel
theorem block1709_0_0 : evaluate ⟨10,3,2⟩ ⟨9,1,2⟩ plan1709 0 0 = true := by decide +kernel
theorem block1728_0_0 : evaluate ⟨10,3,2⟩ ⟨3,3,1⟩ plan1728 0 0 = true := by decide +kernel
theorem block1801_0_0 : evaluate ⟨10,3,2⟩ ⟨10,2,1⟩ plan1801 0 0 = true := by decide +kernel
theorem block2000_0_0 : evaluate ⟨10,3,2⟩ ⟨3,3,2⟩ plan2000 0 0 = true := by decide +kernel
theorem block2009_0_0 : evaluate ⟨10,3,2⟩ ⟨9,1,1⟩ plan2009 0 0 = true := by decide +kernel
theorem block2430_0_0 : evaluate ⟨10,3,2⟩ ⟨10,1,1⟩ plan2430 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
