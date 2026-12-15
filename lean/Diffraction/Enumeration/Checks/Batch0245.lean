import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (5, 7, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0617_2_2 : evaluate ⟨5,7,2⟩ ⟨4,1,1⟩ plan0617 2 2 = true := by decide +kernel
theorem block0617_2_3 : evaluate ⟨5,7,2⟩ ⟨4,1,1⟩ plan0617 2 3 = true := by decide +kernel
theorem block0678_0_0 : evaluate ⟨5,7,2⟩ ⟨3,6,2⟩ plan0678 0 0 = true := by decide +kernel
theorem block0722_3_0 : evaluate ⟨5,7,2⟩ ⟨4,2,1⟩ plan0722 3 0 = true := by decide +kernel
theorem block0722_3_1 : evaluate ⟨5,7,2⟩ ⟨4,2,1⟩ plan0722 3 1 = true := by decide +kernel
theorem block0722_2_1 : evaluate ⟨5,7,2⟩ ⟨4,2,1⟩ plan0722 2 1 = true := by decide +kernel
theorem block0722_3_4 : evaluate ⟨5,7,2⟩ ⟨4,2,1⟩ plan0722 3 4 = true := by decide +kernel
theorem block0722_3_5 : evaluate ⟨5,7,2⟩ ⟨4,2,1⟩ plan0722 3 5 = true := by decide +kernel
theorem block0722_2_3 : evaluate ⟨5,7,2⟩ ⟨4,2,1⟩ plan0722 2 3 = true := by decide +kernel
theorem block0794_1_0 : evaluate ⟨5,7,2⟩ ⟨3,5,2⟩ plan0794 1 0 = true := by decide +kernel
theorem block0794_1_1 : evaluate ⟨5,7,2⟩ ⟨3,5,2⟩ plan0794 1 1 = true := by decide +kernel
theorem block0797_3_0 : evaluate ⟨5,7,2⟩ ⟨4,3,1⟩ plan0797 3 0 = true := by decide +kernel
theorem block0797_3_1 : evaluate ⟨5,7,2⟩ ⟨4,3,1⟩ plan0797 3 1 = true := by decide +kernel
theorem block0797_3_2 : evaluate ⟨5,7,2⟩ ⟨4,3,1⟩ plan0797 3 2 = true := by decide +kernel
theorem block0797_3_3 : evaluate ⟨5,7,2⟩ ⟨4,3,1⟩ plan0797 3 3 = true := by decide +kernel
theorem block0797_3_4 : evaluate ⟨5,7,2⟩ ⟨4,3,1⟩ plan0797 3 4 = true := by decide +kernel
theorem block0797_3_5 : evaluate ⟨5,7,2⟩ ⟨4,3,1⟩ plan0797 3 5 = true := by decide +kernel
theorem block0797_3_6 : evaluate ⟨5,7,2⟩ ⟨4,3,1⟩ plan0797 3 6 = true := by decide +kernel
theorem block0797_3_7 : evaluate ⟨5,7,2⟩ ⟨4,3,1⟩ plan0797 3 7 = true := by decide +kernel
theorem block0830_0_0 : evaluate ⟨5,7,2⟩ ⟨5,3,2⟩ plan0830 0 0 = true := by decide +kernel
theorem block0905_2_0 : evaluate ⟨5,7,2⟩ ⟨3,4,2⟩ plan0905 2 0 = true := by decide +kernel
theorem block0905_3_2 : evaluate ⟨5,7,2⟩ ⟨3,4,2⟩ plan0905 3 2 = true := by decide +kernel
theorem block0905_3_3 : evaluate ⟨5,7,2⟩ ⟨3,4,2⟩ plan0905 3 3 = true := by decide +kernel
theorem block0905_3_4 : evaluate ⟨5,7,2⟩ ⟨3,4,2⟩ plan0905 3 4 = true := by decide +kernel

end Diffraction.Enumeration.Checks
