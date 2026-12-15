import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (12, 3, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0331_3_1 : evaluate ⟨12,3,2⟩ ⟨6,2,2⟩ plan0331 3 1 = true := by decide +kernel
theorem block0331_3_2 : evaluate ⟨12,3,2⟩ ⟨6,2,2⟩ plan0331 3 2 = true := by decide +kernel
theorem block0331_3_3 : evaluate ⟨12,3,2⟩ ⟨6,2,2⟩ plan0331 3 3 = true := by decide +kernel
theorem block0331_4_8 : evaluate ⟨12,3,2⟩ ⟨6,2,2⟩ plan0331 4 8 = true := by decide +kernel
theorem block0331_4_9 : evaluate ⟨12,3,2⟩ ⟨6,2,2⟩ plan0331 4 9 = true := by decide +kernel
theorem block0331_4_10 : evaluate ⟨12,3,2⟩ ⟨6,2,2⟩ plan0331 4 10 = true := by decide +kernel
theorem block0331_4_11 : evaluate ⟨12,3,2⟩ ⟨6,2,2⟩ plan0331 4 11 = true := by decide +kernel
theorem block0331_4_12 : evaluate ⟨12,3,2⟩ ⟨6,2,2⟩ plan0331 4 12 = true := by decide +kernel
theorem block0331_4_13 : evaluate ⟨12,3,2⟩ ⟨6,2,2⟩ plan0331 4 13 = true := by decide +kernel
theorem block0331_4_14 : evaluate ⟨12,3,2⟩ ⟨6,2,2⟩ plan0331 4 14 = true := by decide +kernel
theorem block0331_4_15 : evaluate ⟨12,3,2⟩ ⟨6,2,2⟩ plan0331 4 15 = true := by decide +kernel
theorem block0341_5_0 : evaluate ⟨12,3,2⟩ ⟨8,2,1⟩ plan0341 5 0 = true := by decide +kernel
theorem block0341_5_1 : evaluate ⟨12,3,2⟩ ⟨8,2,1⟩ plan0341 5 1 = true := by decide +kernel
theorem block0341_5_2 : evaluate ⟨12,3,2⟩ ⟨8,2,1⟩ plan0341 5 2 = true := by decide +kernel
theorem block0341_5_3 : evaluate ⟨12,3,2⟩ ⟨8,2,1⟩ plan0341 5 3 = true := by decide +kernel
theorem block0341_5_4 : evaluate ⟨12,3,2⟩ ⟨8,2,1⟩ plan0341 5 4 = true := by decide +kernel
theorem block0341_5_5 : evaluate ⟨12,3,2⟩ ⟨8,2,1⟩ plan0341 5 5 = true := by decide +kernel
theorem block0341_5_6 : evaluate ⟨12,3,2⟩ ⟨8,2,1⟩ plan0341 5 6 = true := by decide +kernel
theorem block0341_5_7 : evaluate ⟨12,3,2⟩ ⟨8,2,1⟩ plan0341 5 7 = true := by decide +kernel
theorem block0341_5_8 : evaluate ⟨12,3,2⟩ ⟨8,2,1⟩ plan0341 5 8 = true := by decide +kernel
theorem block0341_5_9 : evaluate ⟨12,3,2⟩ ⟨8,2,1⟩ plan0341 5 9 = true := by decide +kernel

end Diffraction.Enumeration.Checks
