import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (6, 4, 3). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block1091_2_3 : evaluate ⟨6,4,3⟩ ⟨4,3,1⟩ plan1091 2 3 = true := by decide +kernel
theorem block1219_0_0 : evaluate ⟨6,4,3⟩ ⟨3,3,3⟩ plan1219 0 0 = true := by decide +kernel
theorem block1250_1_0 : evaluate ⟨6,4,3⟩ ⟨5,2,1⟩ plan1250 1 0 = true := by decide +kernel
theorem block1250_1_1 : evaluate ⟨6,4,3⟩ ⟨5,2,1⟩ plan1250 1 1 = true := by decide +kernel
theorem block1272_0_0 : evaluate ⟨6,4,3⟩ ⟨6,2,2⟩ plan1272 0 0 = true := by decide +kernel
theorem block1439_0_0 : evaluate ⟨6,4,3⟩ ⟨3,2,3⟩ plan1439 0 0 = true := by decide +kernel
theorem block1463_1_0 : evaluate ⟨6,4,3⟩ ⟨5,3,1⟩ plan1463 1 0 = true := by decide +kernel
theorem block1463_1_1 : evaluate ⟨6,4,3⟩ ⟨5,3,1⟩ plan1463 1 1 = true := by decide +kernel
theorem block1500_0_0 : evaluate ⟨6,4,3⟩ ⟨3,4,2⟩ plan1500 0 0 = true := by decide +kernel
theorem block1526_0_0 : evaluate ⟨6,4,3⟩ ⟨5,1,2⟩ plan1526 0 0 = true := by decide +kernel
theorem block1754_0_0 : evaluate ⟨6,4,3⟩ ⟨5,4,1⟩ plan1754 0 0 = true := by decide +kernel
theorem block1773_0_0 : evaluate ⟨6,4,3⟩ ⟨3,1,3⟩ plan1773 0 0 = true := by decide +kernel
theorem block1841_0_0 : evaluate ⟨6,4,3⟩ ⟨4,4,1⟩ plan1841 0 0 = true := by decide +kernel
theorem block1848_0_0 : evaluate ⟨6,4,3⟩ ⟨4,1,3⟩ plan1848 0 0 = true := by decide +kernel
theorem block1870_0_0 : evaluate ⟨6,4,3⟩ ⟨6,3,1⟩ plan1870 0 0 = true := by decide +kernel
theorem block1968_0_0 : evaluate ⟨6,4,3⟩ ⟨5,1,3⟩ plan1968 0 0 = true := by decide +kernel
theorem block1985_0_0 : evaluate ⟨6,4,3⟩ ⟨3,4,1⟩ plan1985 0 0 = true := by decide +kernel
theorem block2062_0_0 : evaluate ⟨6,4,3⟩ ⟨6,2,1⟩ plan2062 0 0 = true := by decide +kernel
theorem block2094_0_0 : evaluate ⟨6,4,3⟩ ⟨6,1,3⟩ plan2094 0 0 = true := by decide +kernel
theorem block2192_0_0 : evaluate ⟨6,4,3⟩ ⟨6,1,2⟩ plan2192 0 0 = true := by decide +kernel
theorem block2279_0_0 : evaluate ⟨6,4,3⟩ ⟨6,1,1⟩ plan2279 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
