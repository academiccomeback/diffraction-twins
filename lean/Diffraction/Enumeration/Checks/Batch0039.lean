import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (6, 8, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0625_4_15 : evaluate ⟨6,8,1⟩ ⟨5,6,1⟩ plan0625 4 15 = true := by decide +kernel
theorem block0824_0_0 : evaluate ⟨6,8,1⟩ ⟨6,5,1⟩ plan0824 0 0 = true := by decide +kernel
theorem block0857_3_0 : evaluate ⟨6,8,1⟩ ⟨3,4,1⟩ plan0857 3 0 = true := by decide +kernel
theorem block0857_3_1 : evaluate ⟨6,8,1⟩ ⟨3,4,1⟩ plan0857 3 1 = true := by decide +kernel
theorem block0857_4_4 : evaluate ⟨6,8,1⟩ ⟨3,4,1⟩ plan0857 4 4 = true := by decide +kernel
theorem block0857_4_5 : evaluate ⟨6,8,1⟩ ⟨3,4,1⟩ plan0857 4 5 = true := by decide +kernel
theorem block0857_4_6 : evaluate ⟨6,8,1⟩ ⟨3,4,1⟩ plan0857 4 6 = true := by decide +kernel
theorem block0857_4_7 : evaluate ⟨6,8,1⟩ ⟨3,4,1⟩ plan0857 4 7 = true := by decide +kernel
theorem block0857_4_8 : evaluate ⟨6,8,1⟩ ⟨3,4,1⟩ plan0857 4 8 = true := by decide +kernel
theorem block0857_4_9 : evaluate ⟨6,8,1⟩ ⟨3,4,1⟩ plan0857 4 9 = true := by decide +kernel
theorem block0857_4_10 : evaluate ⟨6,8,1⟩ ⟨3,4,1⟩ plan0857 4 10 = true := by decide +kernel
theorem block0857_4_11 : evaluate ⟨6,8,1⟩ ⟨3,4,1⟩ plan0857 4 11 = true := by decide +kernel
theorem block0857_3_6 : evaluate ⟨6,8,1⟩ ⟨3,4,1⟩ plan0857 3 6 = true := by decide +kernel
theorem block0857_4_14 : evaluate ⟨6,8,1⟩ ⟨3,4,1⟩ plan0857 4 14 = true := by decide +kernel
theorem block0857_4_15 : evaluate ⟨6,8,1⟩ ⟨3,4,1⟩ plan0857 4 15 = true := by decide +kernel
theorem block0858_2_0 : evaluate ⟨6,8,1⟩ ⟨5,5,1⟩ plan0858 2 0 = true := by decide +kernel
theorem block0858_3_2 : evaluate ⟨6,8,1⟩ ⟨5,5,1⟩ plan0858 3 2 = true := by decide +kernel
theorem block0858_3_3 : evaluate ⟨6,8,1⟩ ⟨5,5,1⟩ plan0858 3 3 = true := by decide +kernel
theorem block0858_3_4 : evaluate ⟨6,8,1⟩ ⟨5,5,1⟩ plan0858 3 4 = true := by decide +kernel
theorem block0858_3_5 : evaluate ⟨6,8,1⟩ ⟨5,5,1⟩ plan0858 3 5 = true := by decide +kernel
theorem block0858_3_6 : evaluate ⟨6,8,1⟩ ⟨5,5,1⟩ plan0858 3 6 = true := by decide +kernel
theorem block0858_3_7 : evaluate ⟨6,8,1⟩ ⟨5,5,1⟩ plan0858 3 7 = true := by decide +kernel
theorem block1046_0_0 : evaluate ⟨6,8,1⟩ ⟨4,2,1⟩ plan1046 0 0 = true := by decide +kernel
theorem block1047_2_0 : evaluate ⟨6,8,1⟩ ⟨4,3,1⟩ plan1047 2 0 = true := by decide +kernel
theorem block1047_2_1 : evaluate ⟨6,8,1⟩ ⟨4,3,1⟩ plan1047 2 1 = true := by decide +kernel

end Diffraction.Enumeration.Checks
