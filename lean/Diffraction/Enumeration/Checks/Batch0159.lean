import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (5, 3, 3). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block1749_0_0 : evaluate ⟨5,3,3⟩ ⟨4,2,3⟩ plan1749 0 0 = true := by decide +kernel
theorem block1750_0_0 : evaluate ⟨5,3,3⟩ ⟨4,3,2⟩ plan1750 0 0 = true := by decide +kernel
theorem block1767_0_0 : evaluate ⟨5,3,3⟩ ⟨3,1,2⟩ plan1767 0 0 = true := by decide +kernel
theorem block1768_0_0 : evaluate ⟨5,3,3⟩ ⟨3,2,1⟩ plan1768 0 0 = true := by decide +kernel
theorem block1884_0_0 : evaluate ⟨5,3,3⟩ ⟨4,1,1⟩ plan1884 0 0 = true := by decide +kernel
theorem block1898_0_0 : evaluate ⟨5,3,3⟩ ⟨3,2,2⟩ plan1898 0 0 = true := by decide +kernel
theorem block1899_0_0 : evaluate ⟨5,3,3⟩ ⟨4,2,2⟩ plan1899 0 0 = true := by decide +kernel
theorem block2016_0_0 : evaluate ⟨5,3,3⟩ ⟨5,2,2⟩ plan2016 0 0 = true := by decide +kernel
theorem block2154_0_0 : evaluate ⟨5,3,3⟩ ⟨3,2,3⟩ plan2154 0 0 = true := by decide +kernel
theorem block2155_0_0 : evaluate ⟨5,3,3⟩ ⟨3,3,2⟩ plan2155 0 0 = true := by decide +kernel
theorem block2186_0_0 : evaluate ⟨5,3,3⟩ ⟨4,1,2⟩ plan2186 0 0 = true := by decide +kernel
theorem block2187_0_0 : evaluate ⟨5,3,3⟩ ⟨4,2,1⟩ plan2187 0 0 = true := by decide +kernel
theorem block2404_0_0 : evaluate ⟨5,3,3⟩ ⟨4,1,3⟩ plan2404 0 0 = true := by decide +kernel
theorem block2405_0_0 : evaluate ⟨5,3,3⟩ ⟨4,3,1⟩ plan2405 0 0 = true := by decide +kernel
theorem block2414_0_0 : evaluate ⟨5,3,3⟩ ⟨3,1,3⟩ plan2414 0 0 = true := by decide +kernel
theorem block2415_0_0 : evaluate ⟨5,3,3⟩ ⟨3,3,1⟩ plan2415 0 0 = true := by decide +kernel
theorem block2482_0_0 : evaluate ⟨5,3,3⟩ ⟨5,1,2⟩ plan2482 0 0 = true := by decide +kernel
theorem block2483_0_0 : evaluate ⟨5,3,3⟩ ⟨5,2,1⟩ plan2483 0 0 = true := by decide +kernel
theorem block2536_0_0 : evaluate ⟨5,3,3⟩ ⟨5,1,1⟩ plan2536 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
