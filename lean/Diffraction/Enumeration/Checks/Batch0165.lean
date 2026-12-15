import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (5, 5, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0928_0_0 : evaluate ⟨5,5,2⟩ ⟨4,4,2⟩ plan0928 0 0 = true := by decide +kernel
theorem block0971_0_0 : evaluate ⟨5,5,2⟩ ⟨3,2,1⟩ plan0971 0 0 = true := by decide +kernel
theorem block1435_0_0 : evaluate ⟨5,5,2⟩ ⟨4,3,2⟩ plan1435 0 0 = true := by decide +kernel
theorem block1483_0_0 : evaluate ⟨5,5,2⟩ ⟨3,3,1⟩ plan1483 0 0 = true := by decide +kernel
theorem block1628_0_0 : evaluate ⟨5,5,2⟩ ⟨4,1,1⟩ plan1628 0 0 = true := by decide +kernel
theorem block1681_0_0 : evaluate ⟨5,5,2⟩ ⟨3,4,2⟩ plan1681 0 0 = true := by decide +kernel
theorem block1721_0_0 : evaluate ⟨5,5,2⟩ ⟨4,2,1⟩ plan1721 0 0 = true := by decide +kernel
theorem block1819_0_0 : evaluate ⟨5,5,2⟩ ⟨3,3,2⟩ plan1819 0 0 = true := by decide +kernel
theorem block1827_0_0 : evaluate ⟨5,5,2⟩ ⟨4,3,1⟩ plan1827 0 0 = true := by decide +kernel
theorem block1928_0_0 : evaluate ⟨5,5,2⟩ ⟨3,2,2⟩ plan1928 0 0 = true := by decide +kernel
theorem block1936_0_0 : evaluate ⟨5,5,2⟩ ⟨4,2,2⟩ plan1936 0 0 = true := by decide +kernel
theorem block1937_0_0 : evaluate ⟨5,5,2⟩ ⟨4,4,1⟩ plan1937 0 0 = true := by decide +kernel
theorem block1951_0_0 : evaluate ⟨5,5,2⟩ ⟨3,4,1⟩ plan1951 0 0 = true := by decide +kernel
theorem block2017_0_0 : evaluate ⟨5,5,2⟩ ⟨5,4,1⟩ plan2017 0 0 = true := by decide +kernel
theorem block2032_0_0 : evaluate ⟨5,5,2⟩ ⟨5,2,2⟩ plan2032 0 0 = true := by decide +kernel
theorem block2081_0_0 : evaluate ⟨5,5,2⟩ ⟨4,5,1⟩ plan2081 0 0 = true := by decide +kernel
theorem block2084_0_0 : evaluate ⟨5,5,2⟩ ⟨3,1,2⟩ plan2084 0 0 = true := by decide +kernel
theorem block2206_0_0 : evaluate ⟨5,5,2⟩ ⟨5,3,1⟩ plan2206 0 0 = true := by decide +kernel
theorem block2338_0_0 : evaluate ⟨5,5,2⟩ ⟨5,2,1⟩ plan2338 0 0 = true := by decide +kernel
theorem block2347_0_0 : evaluate ⟨5,5,2⟩ ⟨3,5,1⟩ plan2347 0 0 = true := by decide +kernel
theorem block2360_0_0 : evaluate ⟨5,5,2⟩ ⟨4,1,2⟩ plan2360 0 0 = true := by decide +kernel
theorem block2505_0_0 : evaluate ⟨5,5,2⟩ ⟨5,1,1⟩ plan2505 0 0 = true := by decide +kernel
theorem block2531_0_0 : evaluate ⟨5,5,2⟩ ⟨5,1,2⟩ plan2531 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
