import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (4, 13, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0387_0_0 : evaluate ⟨4,13,1⟩ ⟨4,10,1⟩ plan0387 0 0 = true := by decide +kernel
theorem block0554_0_0 : evaluate ⟨4,13,1⟩ ⟨4,9,1⟩ plan0554 0 0 = true := by decide +kernel
theorem block0748_0_0 : evaluate ⟨4,13,1⟩ ⟨4,8,1⟩ plan0748 0 0 = true := by decide +kernel
theorem block0836_0_0 : evaluate ⟨4,13,1⟩ ⟨3,2,1⟩ plan0836 0 0 = true := by decide +kernel
theorem block0837_0_0 : evaluate ⟨4,13,1⟩ ⟨3,3,1⟩ plan0837 0 0 = true := by decide +kernel
theorem block0838_0_0 : evaluate ⟨4,13,1⟩ ⟨3,4,1⟩ plan0838 0 0 = true := by decide +kernel
theorem block0839_0_0 : evaluate ⟨4,13,1⟩ ⟨3,5,1⟩ plan0839 0 0 = true := by decide +kernel
theorem block0840_2_0 : evaluate ⟨4,13,1⟩ ⟨3,6,1⟩ plan0840 2 0 = true := by decide +kernel
theorem block0840_3_2 : evaluate ⟨4,13,1⟩ ⟨3,6,1⟩ plan0840 3 2 = true := by decide +kernel
theorem block0840_3_3 : evaluate ⟨4,13,1⟩ ⟨3,6,1⟩ plan0840 3 3 = true := by decide +kernel
theorem block0840_3_4 : evaluate ⟨4,13,1⟩ ⟨3,6,1⟩ plan0840 3 4 = true := by decide +kernel
theorem block0840_3_5 : evaluate ⟨4,13,1⟩ ⟨3,6,1⟩ plan0840 3 5 = true := by decide +kernel
theorem block0840_2_3 : evaluate ⟨4,13,1⟩ ⟨3,6,1⟩ plan0840 2 3 = true := by decide +kernel
theorem block0841_2_0 : evaluate ⟨4,13,1⟩ ⟨3,7,1⟩ plan0841 2 0 = true := by decide +kernel
theorem block0841_3_2 : evaluate ⟨4,13,1⟩ ⟨3,7,1⟩ plan0841 3 2 = true := by decide +kernel
theorem block0841_4_6 : evaluate ⟨4,13,1⟩ ⟨3,7,1⟩ plan0841 4 6 = true := by decide +kernel
theorem block0841_4_7 : evaluate ⟨4,13,1⟩ ⟨3,7,1⟩ plan0841 4 7 = true := by decide +kernel
theorem block0841_3_4 : evaluate ⟨4,13,1⟩ ⟨3,7,1⟩ plan0841 3 4 = true := by decide +kernel
theorem block0841_4_10 : evaluate ⟨4,13,1⟩ ⟨3,7,1⟩ plan0841 4 10 = true := by decide +kernel
theorem block0841_4_11 : evaluate ⟨4,13,1⟩ ⟨3,7,1⟩ plan0841 4 11 = true := by decide +kernel
theorem block0841_3_6 : evaluate ⟨4,13,1⟩ ⟨3,7,1⟩ plan0841 3 6 = true := by decide +kernel
theorem block0841_4_14 : evaluate ⟨4,13,1⟩ ⟨3,7,1⟩ plan0841 4 14 = true := by decide +kernel
theorem block0841_4_15 : evaluate ⟨4,13,1⟩ ⟨3,7,1⟩ plan0841 4 15 = true := by decide +kernel
theorem block0842_2_0 : evaluate ⟨4,13,1⟩ ⟨3,8,1⟩ plan0842 2 0 = true := by decide +kernel
theorem block0842_3_2 : evaluate ⟨4,13,1⟩ ⟨3,8,1⟩ plan0842 3 2 = true := by decide +kernel
theorem block0842_4_6 : evaluate ⟨4,13,1⟩ ⟨3,8,1⟩ plan0842 4 6 = true := by decide +kernel
theorem block0842_4_7 : evaluate ⟨4,13,1⟩ ⟨3,8,1⟩ plan0842 4 7 = true := by decide +kernel
theorem block0842_3_4 : evaluate ⟨4,13,1⟩ ⟨3,8,1⟩ plan0842 3 4 = true := by decide +kernel
theorem block0842_4_10 : evaluate ⟨4,13,1⟩ ⟨3,8,1⟩ plan0842 4 10 = true := by decide +kernel

end Diffraction.Enumeration.Checks
