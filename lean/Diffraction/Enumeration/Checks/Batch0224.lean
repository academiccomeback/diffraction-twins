import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (17, 2, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0003_1_0 : evaluate ⟨17,2,2⟩ ⟨4,1,1⟩ plan0003 1 0 = true := by decide +kernel
theorem block0003_3_4 : evaluate ⟨17,2,2⟩ ⟨4,1,1⟩ plan0003 3 4 = true := by decide +kernel
theorem block0003_5_20 : evaluate ⟨17,2,2⟩ ⟨4,1,1⟩ plan0003 5 20 = true := by decide +kernel
theorem block0003_5_21 : evaluate ⟨17,2,2⟩ ⟨4,1,1⟩ plan0003 5 21 = true := by decide +kernel
theorem block0003_4_11 : evaluate ⟨17,2,2⟩ ⟨4,1,1⟩ plan0003 4 11 = true := by decide +kernel
theorem block0003_5_24 : evaluate ⟨17,2,2⟩ ⟨4,1,1⟩ plan0003 5 24 = true := by decide +kernel
theorem block0003_5_25 : evaluate ⟨17,2,2⟩ ⟨4,1,1⟩ plan0003 5 25 = true := by decide +kernel
theorem block0003_4_13 : evaluate ⟨17,2,2⟩ ⟨4,1,1⟩ plan0003 4 13 = true := by decide +kernel
theorem block0003_3_7 : evaluate ⟨17,2,2⟩ ⟨4,1,1⟩ plan0003 3 7 = true := by decide +kernel
theorem block0007_1_0 : evaluate ⟨17,2,2⟩ ⟨14,2,2⟩ plan0007 1 0 = true := by decide +kernel
theorem block0007_2_2 : evaluate ⟨17,2,2⟩ ⟨14,2,2⟩ plan0007 2 2 = true := by decide +kernel
theorem block0007_2_3 : evaluate ⟨17,2,2⟩ ⟨14,2,2⟩ plan0007 2 3 = true := by decide +kernel
theorem block0008_1_0 : evaluate ⟨17,2,2⟩ ⟨5,1,1⟩ plan0008 1 0 = true := by decide +kernel
theorem block0008_3_4 : evaluate ⟨17,2,2⟩ ⟨5,1,1⟩ plan0008 3 4 = true := by decide +kernel
theorem block0008_3_5 : evaluate ⟨17,2,2⟩ ⟨5,1,1⟩ plan0008 3 5 = true := by decide +kernel
theorem block0008_3_6 : evaluate ⟨17,2,2⟩ ⟨5,1,1⟩ plan0008 3 6 = true := by decide +kernel
theorem block0008_3_7 : evaluate ⟨17,2,2⟩ ⟨5,1,1⟩ plan0008 3 7 = true := by decide +kernel
theorem block0012_0_0 : evaluate ⟨17,2,2⟩ ⟨13,2,2⟩ plan0012 0 0 = true := by decide +kernel
theorem block0013_1_0 : evaluate ⟨17,2,2⟩ ⟨6,1,1⟩ plan0013 1 0 = true := by decide +kernel
theorem block0013_4_8 : evaluate ⟨17,2,2⟩ ⟨6,1,1⟩ plan0013 4 8 = true := by decide +kernel
theorem block0013_6_36 : evaluate ⟨17,2,2⟩ ⟨6,1,1⟩ plan0013 6 36 = true := by decide +kernel
theorem block0013_6_37 : evaluate ⟨17,2,2⟩ ⟨6,1,1⟩ plan0013 6 37 = true := by decide +kernel
theorem block0013_5_19 : evaluate ⟨17,2,2⟩ ⟨6,1,1⟩ plan0013 5 19 = true := by decide +kernel
theorem block0013_6_40 : evaluate ⟨17,2,2⟩ ⟨6,1,1⟩ plan0013 6 40 = true := by decide +kernel
theorem block0013_6_41 : evaluate ⟨17,2,2⟩ ⟨6,1,1⟩ plan0013 6 41 = true := by decide +kernel
theorem block0013_5_21 : evaluate ⟨17,2,2⟩ ⟨6,1,1⟩ plan0013 5 21 = true := by decide +kernel
theorem block0013_4_11 : evaluate ⟨17,2,2⟩ ⟨6,1,1⟩ plan0013 4 11 = true := by decide +kernel
theorem block0013_4_12 : evaluate ⟨17,2,2⟩ ⟨6,1,1⟩ plan0013 4 12 = true := by decide +kernel

end Diffraction.Enumeration.Checks
