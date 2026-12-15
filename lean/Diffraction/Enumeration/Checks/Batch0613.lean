import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (12, 3, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0728_4_15 : evaluate ⟨12,3,2⟩ ⟨7,1,2⟩ plan0728 4 15 = true := by decide +kernel
theorem block0796_3_0 : evaluate ⟨12,3,2⟩ ⟨6,3,1⟩ plan0796 3 0 = true := by decide +kernel
theorem block0796_3_1 : evaluate ⟨12,3,2⟩ ⟨6,3,1⟩ plan0796 3 1 = true := by decide +kernel
theorem block0796_3_2 : evaluate ⟨12,3,2⟩ ⟨6,3,1⟩ plan0796 3 2 = true := by decide +kernel
theorem block0796_3_3 : evaluate ⟨12,3,2⟩ ⟨6,3,1⟩ plan0796 3 3 = true := by decide +kernel
theorem block0796_4_8 : evaluate ⟨12,3,2⟩ ⟨6,3,1⟩ plan0796 4 8 = true := by decide +kernel
theorem block0796_4_9 : evaluate ⟨12,3,2⟩ ⟨6,3,1⟩ plan0796 4 9 = true := by decide +kernel
theorem block0796_3_5 : evaluate ⟨12,3,2⟩ ⟨6,3,1⟩ plan0796 3 5 = true := by decide +kernel
theorem block0796_4_12 : evaluate ⟨12,3,2⟩ ⟨6,3,1⟩ plan0796 4 12 = true := by decide +kernel
theorem block0796_4_13 : evaluate ⟨12,3,2⟩ ⟨6,3,1⟩ plan0796 4 13 = true := by decide +kernel
theorem block0796_4_14 : evaluate ⟨12,3,2⟩ ⟨6,3,1⟩ plan0796 4 14 = true := by decide +kernel
theorem block0796_4_15 : evaluate ⟨12,3,2⟩ ⟨6,3,1⟩ plan0796 4 15 = true := by decide +kernel
theorem block0799_3_0 : evaluate ⟨12,3,2⟩ ⟨8,1,2⟩ plan0799 3 0 = true := by decide +kernel
theorem block0799_3_1 : evaluate ⟨12,3,2⟩ ⟨8,1,2⟩ plan0799 3 1 = true := by decide +kernel
theorem block0799_3_2 : evaluate ⟨12,3,2⟩ ⟨8,1,2⟩ plan0799 3 2 = true := by decide +kernel
theorem block0799_3_3 : evaluate ⟨12,3,2⟩ ⟨8,1,2⟩ plan0799 3 3 = true := by decide +kernel
theorem block0799_4_8 : evaluate ⟨12,3,2⟩ ⟨8,1,2⟩ plan0799 4 8 = true := by decide +kernel
theorem block0799_4_9 : evaluate ⟨12,3,2⟩ ⟨8,1,2⟩ plan0799 4 9 = true := by decide +kernel
theorem block0799_4_10 : evaluate ⟨12,3,2⟩ ⟨8,1,2⟩ plan0799 4 10 = true := by decide +kernel
theorem block0799_4_11 : evaluate ⟨12,3,2⟩ ⟨8,1,2⟩ plan0799 4 11 = true := by decide +kernel
theorem block0799_4_12 : evaluate ⟨12,3,2⟩ ⟨8,1,2⟩ plan0799 4 12 = true := by decide +kernel
theorem block0799_4_13 : evaluate ⟨12,3,2⟩ ⟨8,1,2⟩ plan0799 4 13 = true := by decide +kernel

end Diffraction.Enumeration.Checks
