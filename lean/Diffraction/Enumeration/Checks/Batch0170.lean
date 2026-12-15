import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (7, 4, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0297_0_0 : evaluate ⟨7,4,2⟩ ⟨4,1,1⟩ plan0297 0 0 = true := by decide +kernel
theorem block0350_0_0 : evaluate ⟨7,4,2⟩ ⟨6,3,2⟩ plan0350 0 0 = true := by decide +kernel
theorem block0372_1_0 : evaluate ⟨7,4,2⟩ ⟨3,2,1⟩ plan0372 1 0 = true := by decide +kernel
theorem block0372_2_2 : evaluate ⟨7,4,2⟩ ⟨3,2,1⟩ plan0372 2 2 = true := by decide +kernel
theorem block0372_2_3 : evaluate ⟨7,4,2⟩ ⟨3,2,1⟩ plan0372 2 3 = true := by decide +kernel
theorem block0697_0_0 : evaluate ⟨7,4,2⟩ ⟨5,3,2⟩ plan0697 0 0 = true := by decide +kernel
theorem block0725_1_0 : evaluate ⟨7,4,2⟩ ⟨4,2,1⟩ plan0725 1 0 = true := by decide +kernel
theorem block0725_3_4 : evaluate ⟨7,4,2⟩ ⟨4,2,1⟩ plan0725 3 4 = true := by decide +kernel
theorem block0725_3_5 : evaluate ⟨7,4,2⟩ ⟨4,2,1⟩ plan0725 3 5 = true := by decide +kernel
theorem block0725_3_6 : evaluate ⟨7,4,2⟩ ⟨4,2,1⟩ plan0725 3 6 = true := by decide +kernel
theorem block0725_3_7 : evaluate ⟨7,4,2⟩ ⟨4,2,1⟩ plan0725 3 7 = true := by decide +kernel
theorem block1025_0_0 : evaluate ⟨7,4,2⟩ ⟨4,4,2⟩ plan1025 0 0 = true := by decide +kernel
theorem block1034_0_0 : evaluate ⟨7,4,2⟩ ⟨5,1,1⟩ plan1034 0 0 = true := by decide +kernel
theorem block1192_0_0 : evaluate ⟨7,4,2⟩ ⟨4,3,2⟩ plan1192 0 0 = true := by decide +kernel
theorem block1206_0_0 : evaluate ⟨7,4,2⟩ ⟨6,2,2⟩ plan1206 0 0 = true := by decide +kernel
theorem block1220_1_0 : evaluate ⟨7,4,2⟩ ⟨5,2,1⟩ plan1220 1 0 = true := by decide +kernel
theorem block1220_2_2 : evaluate ⟨7,4,2⟩ ⟨5,2,1⟩ plan1220 2 2 = true := by decide +kernel
theorem block1220_2_3 : evaluate ⟨7,4,2⟩ ⟨5,2,1⟩ plan1220 2 3 = true := by decide +kernel
theorem block1232_0_0 : evaluate ⟨7,4,2⟩ ⟨3,3,1⟩ plan1232 0 0 = true := by decide +kernel
theorem block1297_0_0 : evaluate ⟨7,4,2⟩ ⟨5,2,2⟩ plan1297 0 0 = true := by decide +kernel
theorem block1301_0_0 : evaluate ⟨7,4,2⟩ ⟨4,3,1⟩ plan1301 0 0 = true := by decide +kernel
theorem block1428_0_0 : evaluate ⟨7,4,2⟩ ⟨4,2,2⟩ plan1428 0 0 = true := by decide +kernel
theorem block1443_1_0 : evaluate ⟨7,4,2⟩ ⟨5,3,1⟩ plan1443 1 0 = true := by decide +kernel
theorem block1443_1_1 : evaluate ⟨7,4,2⟩ ⟨5,3,1⟩ plan1443 1 1 = true := by decide +kernel
theorem block1536_0_0 : evaluate ⟨7,4,2⟩ ⟨6,4,1⟩ plan1536 0 0 = true := by decide +kernel
theorem block1547_0_0 : evaluate ⟨7,4,2⟩ ⟨3,1,2⟩ plan1547 0 0 = true := by decide +kernel
theorem block1581_0_0 : evaluate ⟨7,4,2⟩ ⟨3,2,2⟩ plan1581 0 0 = true := by decide +kernel
theorem block1583_1_0 : evaluate ⟨7,4,2⟩ ⟨6,3,1⟩ plan1583 1 0 = true := by decide +kernel
theorem block1583_1_1 : evaluate ⟨7,4,2⟩ ⟨6,3,1⟩ plan1583 1 1 = true := by decide +kernel
theorem block1677_0_0 : evaluate ⟨7,4,2⟩ ⟨3,3,2⟩ plan1677 0 0 = true := by decide +kernel
theorem block1698_0_0 : evaluate ⟨7,4,2⟩ ⟨6,2,1⟩ plan1698 0 0 = true := by decide +kernel
theorem block1755_0_0 : evaluate ⟨7,4,2⟩ ⟨5,4,1⟩ plan1755 0 0 = true := by decide +kernel
theorem block1775_0_0 : evaluate ⟨7,4,2⟩ ⟨4,1,2⟩ plan1775 0 0 = true := by decide +kernel
theorem block1794_0_0 : evaluate ⟨7,4,2⟩ ⟨7,3,1⟩ plan1794 0 0 = true := by decide +kernel
theorem block1878_0_0 : evaluate ⟨7,4,2⟩ ⟨3,4,2⟩ plan1878 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
