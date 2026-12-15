import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (9, 5, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0450_0_0 : evaluate ⟨9,5,1⟩ ⟨4,1,1⟩ plan0450 0 0 = true := by decide +kernel
theorem block0467_0_0 : evaluate ⟨9,5,1⟩ ⟨3,2,1⟩ plan0467 0 0 = true := by decide +kernel
theorem block0468_0_0 : evaluate ⟨9,5,1⟩ ⟨8,4,1⟩ plan0468 0 0 = true := by decide +kernel
theorem block0639_0_0 : evaluate ⟨9,5,1⟩ ⟨4,2,1⟩ plan0639 0 0 = true := by decide +kernel
theorem block0640_0_0 : evaluate ⟨9,5,1⟩ ⟨7,4,1⟩ plan0640 0 0 = true := by decide +kernel
theorem block0820_0_0 : evaluate ⟨9,5,1⟩ ⟨6,5,1⟩ plan0820 0 0 = true := by decide +kernel
theorem block0828_0_0 : evaluate ⟨9,5,1⟩ ⟨5,1,1⟩ plan0828 0 0 = true := by decide +kernel
theorem block0875_1_0 : evaluate ⟨9,5,1⟩ ⟨5,2,1⟩ plan0875 1 0 = true := by decide +kernel
theorem block0875_2_2 : evaluate ⟨9,5,1⟩ ⟨5,2,1⟩ plan0875 2 2 = true := by decide +kernel
theorem block0875_2_3 : evaluate ⟨9,5,1⟩ ⟨5,2,1⟩ plan0875 2 3 = true := by decide +kernel
theorem block0876_0_0 : evaluate ⟨9,5,1⟩ ⟨6,4,1⟩ plan0876 0 0 = true := by decide +kernel
theorem block1056_0_0 : evaluate ⟨9,5,1⟩ ⟨3,3,1⟩ plan1056 0 0 = true := by decide +kernel
theorem block1057_0_0 : evaluate ⟨9,5,1⟩ ⟨4,3,1⟩ plan1057 0 0 = true := by decide +kernel
theorem block1058_0_0 : evaluate ⟨9,5,1⟩ ⟨5,3,1⟩ plan1058 0 0 = true := by decide +kernel
theorem block1059_0_0 : evaluate ⟨9,5,1⟩ ⟨6,3,1⟩ plan1059 0 0 = true := by decide +kernel
theorem block1060_0_0 : evaluate ⟨9,5,1⟩ ⟨7,3,1⟩ plan1060 0 0 = true := by decide +kernel
theorem block1061_0_0 : evaluate ⟨9,5,1⟩ ⟨8,3,1⟩ plan1061 0 0 = true := by decide +kernel
theorem block1154_0_0 : evaluate ⟨9,5,1⟩ ⟨5,4,1⟩ plan1154 0 0 = true := by decide +kernel
theorem block1155_0_0 : evaluate ⟨9,5,1⟩ ⟨6,2,1⟩ plan1155 0 0 = true := by decide +kernel
theorem block1329_0_0 : evaluate ⟨9,5,1⟩ ⟨5,5,1⟩ plan1329 0 0 = true := by decide +kernel
theorem block1334_0_0 : evaluate ⟨9,5,1⟩ ⟨6,1,1⟩ plan1334 0 0 = true := by decide +kernel
theorem block1396_0_0 : evaluate ⟨9,5,1⟩ ⟨4,4,1⟩ plan1396 0 0 = true := by decide +kernel
theorem block1397_0_0 : evaluate ⟨9,5,1⟩ ⟨7,2,1⟩ plan1397 0 0 = true := by decide +kernel
theorem block1662_0_0 : evaluate ⟨9,5,1⟩ ⟨3,4,1⟩ plan1662 0 0 = true := by decide +kernel
theorem block1663_0_0 : evaluate ⟨9,5,1⟩ ⟨8,2,1⟩ plan1663 0 0 = true := by decide +kernel
theorem block1868_0_0 : evaluate ⟨9,5,1⟩ ⟨4,5,1⟩ plan1868 0 0 = true := by decide +kernel
theorem block1877_0_0 : evaluate ⟨9,5,1⟩ ⟨7,1,1⟩ plan1877 0 0 = true := by decide +kernel
theorem block2036_0_0 : evaluate ⟨9,5,1⟩ ⟨9,2,1⟩ plan2036 0 0 = true := by decide +kernel
theorem block2262_0_0 : evaluate ⟨9,5,1⟩ ⟨3,5,1⟩ plan2262 0 0 = true := by decide +kernel
theorem block2268_0_0 : evaluate ⟨9,5,1⟩ ⟨8,1,1⟩ plan2268 0 0 = true := by decide +kernel
theorem block2534_0_0 : evaluate ⟨9,5,1⟩ ⟨9,1,1⟩ plan2534 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
