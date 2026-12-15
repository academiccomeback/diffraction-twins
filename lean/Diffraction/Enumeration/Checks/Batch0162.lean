import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (6, 4, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0943_0_0 : evaluate ⟨6,4,2⟩ ⟨5,3,2⟩ plan0943 0 0 = true := by decide +kernel
theorem block0972_0_0 : evaluate ⟨6,4,2⟩ ⟨3,2,1⟩ plan0972 0 0 = true := by decide +kernel
theorem block1114_0_0 : evaluate ⟨6,4,2⟩ ⟨4,1,1⟩ plan1114 0 0 = true := by decide +kernel
theorem block1438_0_0 : evaluate ⟨6,4,2⟩ ⟨4,3,2⟩ plan1438 0 0 = true := by decide +kernel
theorem block1484_0_0 : evaluate ⟨6,4,2⟩ ⟨4,2,1⟩ plan1484 0 0 = true := by decide +kernel
theorem block1694_0_0 : evaluate ⟨6,4,2⟩ ⟨5,2,2⟩ plan1694 0 0 = true := by decide +kernel
theorem block1722_0_0 : evaluate ⟨6,4,2⟩ ⟨3,3,1⟩ plan1722 0 0 = true := by decide +kernel
theorem block1821_0_0 : evaluate ⟨6,4,2⟩ ⟨4,2,2⟩ plan1821 0 0 = true := by decide +kernel
theorem block1828_0_0 : evaluate ⟨6,4,2⟩ ⟨4,3,1⟩ plan1828 0 0 = true := by decide +kernel
theorem block1929_0_0 : evaluate ⟨6,4,2⟩ ⟨3,2,2⟩ plan1929 0 0 = true := by decide +kernel
theorem block1932_0_0 : evaluate ⟨6,4,2⟩ ⟨3,3,2⟩ plan1932 0 0 = true := by decide +kernel
theorem block1938_0_0 : evaluate ⟨6,4,2⟩ ⟨5,3,1⟩ plan1938 0 0 = true := by decide +kernel
theorem block1956_0_0 : evaluate ⟨6,4,2⟩ ⟨5,2,1⟩ plan1956 0 0 = true := by decide +kernel
theorem block2011_0_0 : evaluate ⟨6,4,2⟩ ⟨5,4,1⟩ plan2011 0 0 = true := by decide +kernel
theorem block2020_0_0 : evaluate ⟨6,4,2⟩ ⟨3,1,2⟩ plan2020 0 0 = true := by decide +kernel
theorem block2029_0_0 : evaluate ⟨6,4,2⟩ ⟨3,4,2⟩ plan2029 0 0 = true := by decide +kernel
theorem block2033_0_0 : evaluate ⟨6,4,2⟩ ⟨5,1,1⟩ plan2033 0 0 = true := by decide +kernel
theorem block2085_0_0 : evaluate ⟨6,4,2⟩ ⟨6,3,1⟩ plan2085 0 0 = true := by decide +kernel
theorem block2191_0_0 : evaluate ⟨6,4,2⟩ ⟨4,4,1⟩ plan2191 0 0 = true := by decide +kernel
theorem block2209_0_0 : evaluate ⟨6,4,2⟩ ⟨4,1,2⟩ plan2209 0 0 = true := by decide +kernel
theorem block2321_0_0 : evaluate ⟨6,4,2⟩ ⟨3,4,1⟩ plan2321 0 0 = true := by decide +kernel
theorem block2340_0_0 : evaluate ⟨6,4,2⟩ ⟨5,1,2⟩ plan2340 0 0 = true := by decide +kernel
theorem block2364_0_0 : evaluate ⟨6,4,2⟩ ⟨6,2,1⟩ plan2364 0 0 = true := by decide +kernel
theorem block2507_0_0 : evaluate ⟨6,4,2⟩ ⟨6,1,2⟩ plan2507 0 0 = true := by decide +kernel
theorem block2532_0_0 : evaluate ⟨6,4,2⟩ ⟨6,1,1⟩ plan2532 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
