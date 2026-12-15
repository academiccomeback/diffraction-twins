import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (5, 11, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0852_3_2 : evaluate ⟨5,11,1⟩ ⟨4,4,1⟩ plan0852 3 2 = true := by decide +kernel
theorem block0852_3_3 : evaluate ⟨5,11,1⟩ ⟨4,4,1⟩ plan0852 3 3 = true := by decide +kernel
theorem block0852_3_4 : evaluate ⟨5,11,1⟩ ⟨4,4,1⟩ plan0852 3 4 = true := by decide +kernel
theorem block0852_3_5 : evaluate ⟨5,11,1⟩ ⟨4,4,1⟩ plan0852 3 5 = true := by decide +kernel
theorem block0852_2_3 : evaluate ⟨5,11,1⟩ ⟨4,4,1⟩ plan0852 2 3 = true := by decide +kernel
theorem block1044_1_0 : evaluate ⟨5,11,1⟩ ⟨3,9,1⟩ plan1044 1 0 = true := by decide +kernel
theorem block1044_1_1 : evaluate ⟨5,11,1⟩ ⟨3,9,1⟩ plan1044 1 1 = true := by decide +kernel
theorem block1045_0_0 : evaluate ⟨5,11,1⟩ ⟨4,3,1⟩ plan1045 0 0 = true := by decide +kernel
theorem block1103_0_0 : evaluate ⟨5,11,1⟩ ⟨5,5,1⟩ plan1103 0 0 = true := by decide +kernel
theorem block1136_0_0 : evaluate ⟨5,11,1⟩ ⟨3,10,1⟩ plan1136 0 0 = true := by decide +kernel
theorem block1137_0_0 : evaluate ⟨5,11,1⟩ ⟨4,2,1⟩ plan1137 0 0 = true := by decide +kernel
theorem block1344_0_0 : evaluate ⟨5,11,1⟩ ⟨4,1,1⟩ plan1344 0 0 = true := by decide +kernel
theorem block1523_0_0 : evaluate ⟨5,11,1⟩ ⟨5,4,1⟩ plan1523 0 0 = true := by decide +kernel
theorem block1847_0_0 : evaluate ⟨5,11,1⟩ ⟨5,3,1⟩ plan1847 0 0 = true := by decide +kernel
theorem block2159_0_0 : evaluate ⟨5,11,1⟩ ⟨5,2,1⟩ plan2159 0 0 = true := by decide +kernel
theorem block2438_0_0 : evaluate ⟨5,11,1⟩ ⟨5,1,1⟩ plan2438 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
