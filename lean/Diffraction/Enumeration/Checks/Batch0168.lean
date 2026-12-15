import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (9, 3, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0140_0_0 : evaluate ⟨9,3,2⟩ ⟨4,1,1⟩ plan0140 0 0 = true := by decide +kernel
theorem block0399_0_0 : evaluate ⟨9,3,2⟩ ⟨6,3,2⟩ plan0399 0 0 = true := by decide +kernel
theorem block0403_0_0 : evaluate ⟨9,3,2⟩ ⟨5,1,1⟩ plan0403 0 0 = true := by decide +kernel
theorem block0526_0_0 : evaluate ⟨9,3,2⟩ ⟨8,2,2⟩ plan0526 0 0 = true := by decide +kernel
theorem block0540_0_0 : evaluate ⟨9,3,2⟩ ⟨3,2,1⟩ plan0540 0 0 = true := by decide +kernel
theorem block0706_0_0 : evaluate ⟨9,3,2⟩ ⟨7,2,2⟩ plan0706 0 0 = true := by decide +kernel
theorem block0727_0_0 : evaluate ⟨9,3,2⟩ ⟨4,2,1⟩ plan0727 0 0 = true := by decide +kernel
theorem block0819_0_0 : evaluate ⟨9,3,2⟩ ⟨5,3,2⟩ plan0819 0 0 = true := by decide +kernel
theorem block0827_0_0 : evaluate ⟨9,3,2⟩ ⟨6,1,1⟩ plan0827 0 0 = true := by decide +kernel
theorem block0934_0_0 : evaluate ⟨9,3,2⟩ ⟨6,2,2⟩ plan0934 0 0 = true := by decide +kernel
theorem block0956_0_0 : evaluate ⟨9,3,2⟩ ⟨5,2,1⟩ plan0956 0 0 = true := by decide +kernel
theorem block1193_0_0 : evaluate ⟨9,3,2⟩ ⟨5,2,2⟩ plan1193 0 0 = true := by decide +kernel
theorem block1209_0_0 : evaluate ⟨9,3,2⟩ ⟨6,2,1⟩ plan1209 0 0 = true := by decide +kernel
theorem block1318_0_0 : evaluate ⟨9,3,2⟩ ⟨8,3,1⟩ plan1318 0 0 = true := by decide +kernel
theorem block1322_0_0 : evaluate ⟨9,3,2⟩ ⟨3,1,2⟩ plan1322 0 0 = true := by decide +kernel
theorem block1429_0_0 : evaluate ⟨9,3,2⟩ ⟨4,2,2⟩ plan1429 0 0 = true := by decide +kernel
theorem block1448_1_0 : evaluate ⟨9,3,2⟩ ⟨7,2,1⟩ plan1448 1 0 = true := by decide +kernel
theorem block1448_1_1 : evaluate ⟨9,3,2⟩ ⟨7,2,1⟩ plan1448 1 1 = true := by decide +kernel
theorem block1510_0_0 : evaluate ⟨9,3,2⟩ ⟨7,3,1⟩ plan1510 0 0 = true := by decide +kernel
theorem block1530_0_0 : evaluate ⟨9,3,2⟩ ⟨4,1,2⟩ plan1530 0 0 = true := by decide +kernel
theorem block1538_0_0 : evaluate ⟨9,3,2⟩ ⟨4,3,2⟩ plan1538 0 0 = true := by decide +kernel
theorem block1552_0_0 : evaluate ⟨9,3,2⟩ ⟨7,1,1⟩ plan1552 0 0 = true := by decide +kernel
theorem block1594_0_0 : evaluate ⟨9,3,2⟩ ⟨6,3,1⟩ plan1594 0 0 = true := by decide +kernel
theorem block1599_0_0 : evaluate ⟨9,3,2⟩ ⟨5,1,2⟩ plan1599 0 0 = true := by decide +kernel
theorem block1675_0_0 : evaluate ⟨9,3,2⟩ ⟨3,2,2⟩ plan1675 0 0 = true := by decide +kernel
theorem block1684_0_0 : evaluate ⟨9,3,2⟩ ⟨8,2,1⟩ plan1684 0 0 = true := by decide +kernel
theorem block1707_0_0 : evaluate ⟨9,3,2⟩ ⟨5,3,1⟩ plan1707 0 0 = true := by decide +kernel
theorem block1727_0_0 : evaluate ⟨9,3,2⟩ ⟨6,1,2⟩ plan1727 0 0 = true := by decide +kernel
theorem block1829_0_0 : evaluate ⟨9,3,2⟩ ⟨4,3,1⟩ plan1829 0 0 = true := by decide +kernel
theorem block1830_0_0 : evaluate ⟨9,3,2⟩ ⟨7,1,2⟩ plan1830 0 0 = true := by decide +kernel
theorem block1960_0_0 : evaluate ⟨9,3,2⟩ ⟨8,1,2⟩ plan1960 0 0 = true := by decide +kernel
theorem block1971_0_0 : evaluate ⟨9,3,2⟩ ⟨3,3,1⟩ plan1971 0 0 = true := by decide +kernel
theorem block2035_0_0 : evaluate ⟨9,3,2⟩ ⟨9,2,1⟩ plan2035 0 0 = true := by decide +kernel
theorem block2070_0_0 : evaluate ⟨9,3,2⟩ ⟨3,3,2⟩ plan2070 0 0 = true := by decide +kernel
theorem block2079_0_0 : evaluate ⟨9,3,2⟩ ⟨8,1,1⟩ plan2079 0 0 = true := by decide +kernel
theorem block2495_0_0 : evaluate ⟨9,3,2⟩ ⟨9,1,1⟩ plan2495 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
