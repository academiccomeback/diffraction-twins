import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (6, 6, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block1370_0_0 : evaluate ⟨6,6,1⟩ ⟨3,2,1⟩ plan1370 0 0 = true := by decide +kernel
theorem block1371_0_0 : evaluate ⟨6,6,1⟩ ⟨5,5,1⟩ plan1371 0 0 = true := by decide +kernel
theorem block1644_0_0 : evaluate ⟨6,6,1⟩ ⟨3,3,1⟩ plan1644 0 0 = true := by decide +kernel
theorem block1645_0_0 : evaluate ⟨6,6,1⟩ ⟨5,4,1⟩ plan1645 0 0 = true := by decide +kernel
theorem block1807_0_0 : evaluate ⟨6,6,1⟩ ⟨4,2,1⟩ plan1807 0 0 = true := by decide +kernel
theorem block1808_0_0 : evaluate ⟨6,6,1⟩ ⟨4,3,1⟩ plan1808 0 0 = true := by decide +kernel
theorem block1809_0_0 : evaluate ⟨6,6,1⟩ ⟨4,4,1⟩ plan1809 0 0 = true := by decide +kernel
theorem block1810_0_0 : evaluate ⟨6,6,1⟩ ⟨4,5,1⟩ plan1810 0 0 = true := by decide +kernel
theorem block1883_0_0 : evaluate ⟨6,6,1⟩ ⟨4,1,1⟩ plan1883 0 0 = true := by decide +kernel
theorem block1906_0_0 : evaluate ⟨6,6,1⟩ ⟨3,4,1⟩ plan1906 0 0 = true := by decide +kernel
theorem block1907_0_0 : evaluate ⟨6,6,1⟩ ⟨5,3,1⟩ plan1907 0 0 = true := by decide +kernel
theorem block2086_0_0 : evaluate ⟨6,6,1⟩ ⟨6,3,1⟩ plan2086 0 0 = true := by decide +kernel
theorem block2113_0_0 : evaluate ⟨6,6,1⟩ ⟨3,5,1⟩ plan2113 0 0 = true := by decide +kernel
theorem block2114_0_0 : evaluate ⟨6,6,1⟩ ⟨5,2,1⟩ plan2114 0 0 = true := by decide +kernel
theorem block2376_0_0 : evaluate ⟨6,6,1⟩ ⟨3,6,1⟩ plan2376 0 0 = true := by decide +kernel
theorem block2385_0_0 : evaluate ⟨6,6,1⟩ ⟨5,1,1⟩ plan2385 0 0 = true := by decide +kernel
theorem block2426_0_0 : evaluate ⟨6,6,1⟩ ⟨6,2,1⟩ plan2426 0 0 = true := by decide +kernel
theorem block2595_0_0 : evaluate ⟨6,6,1⟩ ⟨6,1,1⟩ plan2595 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
