import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (6, 8, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0458_1_0 : evaluate ⟨6,8,1⟩ ⟨3,2,1⟩ plan0458 1 0 = true := by decide +kernel
theorem block0458_1_1 : evaluate ⟨6,8,1⟩ ⟨3,2,1⟩ plan0458 1 1 = true := by decide +kernel
theorem block0459_1_0 : evaluate ⟨6,8,1⟩ ⟨5,7,1⟩ plan0459 1 0 = true := by decide +kernel
theorem block0459_2_2 : evaluate ⟨6,8,1⟩ ⟨5,7,1⟩ plan0459 2 2 = true := by decide +kernel
theorem block0459_2_3 : evaluate ⟨6,8,1⟩ ⟨5,7,1⟩ plan0459 2 3 = true := by decide +kernel
theorem block0624_4_0 : evaluate ⟨6,8,1⟩ ⟨3,3,1⟩ plan0624 4 0 = true := by decide +kernel
theorem block0624_4_1 : evaluate ⟨6,8,1⟩ ⟨3,3,1⟩ plan0624 4 1 = true := by decide +kernel
theorem block0624_3_1 : evaluate ⟨6,8,1⟩ ⟨3,3,1⟩ plan0624 3 1 = true := by decide +kernel
theorem block0624_3_2 : evaluate ⟨6,8,1⟩ ⟨3,3,1⟩ plan0624 3 2 = true := by decide +kernel
theorem block0624_3_3 : evaluate ⟨6,8,1⟩ ⟨3,3,1⟩ plan0624 3 3 = true := by decide +kernel
theorem block0624_4_8 : evaluate ⟨6,8,1⟩ ⟨3,3,1⟩ plan0624 4 8 = true := by decide +kernel
theorem block0624_4_9 : evaluate ⟨6,8,1⟩ ⟨3,3,1⟩ plan0624 4 9 = true := by decide +kernel
theorem block0624_3_5 : evaluate ⟨6,8,1⟩ ⟨3,3,1⟩ plan0624 3 5 = true := by decide +kernel
theorem block0624_3_6 : evaluate ⟨6,8,1⟩ ⟨3,3,1⟩ plan0624 3 6 = true := by decide +kernel
theorem block0624_3_7 : evaluate ⟨6,8,1⟩ ⟨3,3,1⟩ plan0624 3 7 = true := by decide +kernel
theorem block0625_2_0 : evaluate ⟨6,8,1⟩ ⟨5,6,1⟩ plan0625 2 0 = true := by decide +kernel
theorem block0625_3_2 : evaluate ⟨6,8,1⟩ ⟨5,6,1⟩ plan0625 3 2 = true := by decide +kernel
theorem block0625_4_6 : evaluate ⟨6,8,1⟩ ⟨5,6,1⟩ plan0625 4 6 = true := by decide +kernel
theorem block0625_4_7 : evaluate ⟨6,8,1⟩ ⟨5,6,1⟩ plan0625 4 7 = true := by decide +kernel
theorem block0625_3_4 : evaluate ⟨6,8,1⟩ ⟨5,6,1⟩ plan0625 3 4 = true := by decide +kernel
theorem block0625_4_10 : evaluate ⟨6,8,1⟩ ⟨5,6,1⟩ plan0625 4 10 = true := by decide +kernel
theorem block0625_4_11 : evaluate ⟨6,8,1⟩ ⟨5,6,1⟩ plan0625 4 11 = true := by decide +kernel
theorem block0625_3_6 : evaluate ⟨6,8,1⟩ ⟨5,6,1⟩ plan0625 3 6 = true := by decide +kernel
theorem block0625_4_14 : evaluate ⟨6,8,1⟩ ⟨5,6,1⟩ plan0625 4 14 = true := by decide +kernel

end Diffraction.Enumeration.Checks
