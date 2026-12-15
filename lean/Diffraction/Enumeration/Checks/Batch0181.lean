import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (6, 5, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0723_2_1 : evaluate ⟨6,5,2⟩ ⟨3,3,1⟩ plan0723 2 1 = true := by decide +kernel
theorem block0723_2_2 : evaluate ⟨6,5,2⟩ ⟨3,3,1⟩ plan0723 2 2 = true := by decide +kernel
theorem block0723_3_6 : evaluate ⟨6,5,2⟩ ⟨3,3,1⟩ plan0723 3 6 = true := by decide +kernel
theorem block0723_3_7 : evaluate ⟨6,5,2⟩ ⟨3,3,1⟩ plan0723 3 7 = true := by decide +kernel
theorem block0724_2_0 : evaluate ⟨6,5,2⟩ ⟨4,2,1⟩ plan0724 2 0 = true := by decide +kernel
theorem block0724_2_1 : evaluate ⟨6,5,2⟩ ⟨4,2,1⟩ plan0724 2 1 = true := by decide +kernel
theorem block0724_3_4 : evaluate ⟨6,5,2⟩ ⟨4,2,1⟩ plan0724 3 4 = true := by decide +kernel
theorem block0724_3_5 : evaluate ⟨6,5,2⟩ ⟨4,2,1⟩ plan0724 3 5 = true := by decide +kernel
theorem block0724_2_3 : evaluate ⟨6,5,2⟩ ⟨4,2,1⟩ plan0724 2 3 = true := by decide +kernel
theorem block1075_0_0 : evaluate ⟨6,5,2⟩ ⟨4,3,2⟩ plan1075 0 0 = true := by decide +kernel
theorem block1081_3_0 : evaluate ⟨6,5,2⟩ ⟨4,3,1⟩ plan1081 3 0 = true := by decide +kernel
theorem block1081_3_1 : evaluate ⟨6,5,2⟩ ⟨4,3,1⟩ plan1081 3 1 = true := by decide +kernel
theorem block1081_2_1 : evaluate ⟨6,5,2⟩ ⟨4,3,1⟩ plan1081 2 1 = true := by decide +kernel
theorem block1081_3_4 : evaluate ⟨6,5,2⟩ ⟨4,3,1⟩ plan1081 3 4 = true := by decide +kernel
theorem block1081_3_5 : evaluate ⟨6,5,2⟩ ⟨4,3,1⟩ plan1081 3 5 = true := by decide +kernel
theorem block1081_3_6 : evaluate ⟨6,5,2⟩ ⟨4,3,1⟩ plan1081 3 6 = true := by decide +kernel
theorem block1081_3_7 : evaluate ⟨6,5,2⟩ ⟨4,3,1⟩ plan1081 3 7 = true := by decide +kernel
theorem block1416_1_0 : evaluate ⟨6,5,2⟩ ⟨3,2,2⟩ plan1416 1 0 = true := by decide +kernel
theorem block1416_2_2 : evaluate ⟨6,5,2⟩ ⟨3,2,2⟩ plan1416 2 2 = true := by decide +kernel
theorem block1416_2_3 : evaluate ⟨6,5,2⟩ ⟨3,2,2⟩ plan1416 2 3 = true := by decide +kernel
theorem block1420_0_0 : evaluate ⟨6,5,2⟩ ⟨3,3,2⟩ plan1420 0 0 = true := by decide +kernel
theorem block1425_0_0 : evaluate ⟨6,5,2⟩ ⟨3,4,2⟩ plan1425 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
