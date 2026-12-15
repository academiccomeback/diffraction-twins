import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (5, 7, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block1182_4_5 : evaluate ⟨5,7,2⟩ ⟨4,6,1⟩ plan1182 4 5 = true := by decide +kernel
theorem block1182_4_6 : evaluate ⟨5,7,2⟩ ⟨4,6,1⟩ plan1182 4 6 = true := by decide +kernel
theorem block1182_4_7 : evaluate ⟨5,7,2⟩ ⟨4,6,1⟩ plan1182 4 7 = true := by decide +kernel
theorem block1182_4_8 : evaluate ⟨5,7,2⟩ ⟨4,6,1⟩ plan1182 4 8 = true := by decide +kernel
theorem block1182_4_9 : evaluate ⟨5,7,2⟩ ⟨4,6,1⟩ plan1182 4 9 = true := by decide +kernel
theorem block1182_4_10 : evaluate ⟨5,7,2⟩ ⟨4,6,1⟩ plan1182 4 10 = true := by decide +kernel
theorem block1182_4_11 : evaluate ⟨5,7,2⟩ ⟨4,6,1⟩ plan1182 4 11 = true := by decide +kernel
theorem block1182_4_12 : evaluate ⟨5,7,2⟩ ⟨4,6,1⟩ plan1182 4 12 = true := by decide +kernel
theorem block1182_4_13 : evaluate ⟨5,7,2⟩ ⟨4,6,1⟩ plan1182 4 13 = true := by decide +kernel
theorem block1182_3_7 : evaluate ⟨5,7,2⟩ ⟨4,6,1⟩ plan1182 3 7 = true := by decide +kernel
theorem block1264_0_0 : evaluate ⟨5,7,2⟩ ⟨5,5,1⟩ plan1264 0 0 = true := by decide +kernel
theorem block1335_0_0 : evaluate ⟨5,7,2⟩ ⟨4,7,1⟩ plan1335 0 0 = true := by decide +kernel
theorem block1338_0_0 : evaluate ⟨5,7,2⟩ ⟨3,1,2⟩ plan1338 0 0 = true := by decide +kernel
theorem block1424_0_0 : evaluate ⟨5,7,2⟩ ⟨4,2,2⟩ plan1424 0 0 = true := by decide +kernel
theorem block1437_1_0 : evaluate ⟨5,7,2⟩ ⟨3,6,1⟩ plan1437 1 0 = true := by decide +kernel
theorem block1437_1_1 : evaluate ⟨5,7,2⟩ ⟨3,6,1⟩ plan1437 1 1 = true := by decide +kernel
theorem block1522_0_0 : evaluate ⟨5,7,2⟩ ⟨5,4,1⟩ plan1522 0 0 = true := by decide +kernel
theorem block1738_0_0 : evaluate ⟨5,7,2⟩ ⟨5,3,1⟩ plan1738 0 0 = true := by decide +kernel
theorem block1783_0_0 : evaluate ⟨5,7,2⟩ ⟨5,2,2⟩ plan1783 0 0 = true := by decide +kernel
theorem block1952_0_0 : evaluate ⟨5,7,2⟩ ⟨5,2,1⟩ plan1952 0 0 = true := by decide +kernel
theorem block2010_0_0 : evaluate ⟨5,7,2⟩ ⟨3,7,1⟩ plan2010 0 0 = true := by decide +kernel
theorem block2019_0_0 : evaluate ⟨5,7,2⟩ ⟨4,1,2⟩ plan2019 0 0 = true := by decide +kernel
theorem block2232_0_0 : evaluate ⟨5,7,2⟩ ⟨5,1,1⟩ plan2232 0 0 = true := by decide +kernel
theorem block2421_0_0 : evaluate ⟨5,7,2⟩ ⟨5,1,2⟩ plan2421 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
