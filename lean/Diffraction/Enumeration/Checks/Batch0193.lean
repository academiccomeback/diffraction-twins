import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (7, 3, 3). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block1252_0_0 : evaluate ⟨7,3,3⟩ ⟨5,2,1⟩ plan1252 0 0 = true := by decide +kernel
theorem block1619_0_0 : evaluate ⟨7,3,3⟩ ⟨3,3,3⟩ plan1619 0 0 = true := by decide +kernel
theorem block1626_0_0 : evaluate ⟨7,3,3⟩ ⟨6,1,1⟩ plan1626 0 0 = true := by decide +kernel
theorem block1696_0_0 : evaluate ⟨7,3,3⟩ ⟨3,2,3⟩ plan1696 0 0 = true := by decide +kernel
theorem block1697_0_0 : evaluate ⟨7,3,3⟩ ⟨3,3,2⟩ plan1697 0 0 = true := by decide +kernel
theorem block1724_0_0 : evaluate ⟨7,3,3⟩ ⟨6,1,2⟩ plan1724 0 0 = true := by decide +kernel
theorem block1725_0_0 : evaluate ⟨7,3,3⟩ ⟨6,2,1⟩ plan1725 0 0 = true := by decide +kernel
theorem block1833_0_0 : evaluate ⟨7,3,3⟩ ⟨5,1,3⟩ plan1833 0 0 = true := by decide +kernel
theorem block1834_0_0 : evaluate ⟨7,3,3⟩ ⟨5,3,1⟩ plan1834 0 0 = true := by decide +kernel
theorem block1842_0_0 : evaluate ⟨7,3,3⟩ ⟨4,1,3⟩ plan1842 0 0 = true := by decide +kernel
theorem block1843_0_0 : evaluate ⟨7,3,3⟩ ⟨4,3,1⟩ plan1843 0 0 = true := by decide +kernel
theorem block1849_0_0 : evaluate ⟨7,3,3⟩ ⟨6,1,3⟩ plan1849 0 0 = true := by decide +kernel
theorem block1850_0_0 : evaluate ⟨7,3,3⟩ ⟨6,3,1⟩ plan1850 0 0 = true := by decide +kernel
theorem block1860_0_0 : evaluate ⟨7,3,3⟩ ⟨3,1,3⟩ plan1860 0 0 = true := by decide +kernel
theorem block1861_0_0 : evaluate ⟨7,3,3⟩ ⟨3,3,1⟩ plan1861 0 0 = true := by decide +kernel
theorem block2218_0_0 : evaluate ⟨7,3,3⟩ ⟨7,1,2⟩ plan2218 0 0 = true := by decide +kernel
theorem block2219_0_0 : evaluate ⟨7,3,3⟩ ⟨7,2,1⟩ plan2219 0 0 = true := by decide +kernel
theorem block2428_0_0 : evaluate ⟨7,3,3⟩ ⟨7,1,1⟩ plan2428 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
