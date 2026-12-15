import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (17, 2, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0013_4_13 : evaluate ⟨17,2,2⟩ ⟨6,1,1⟩ plan0013 4 13 = true := by decide +kernel
theorem block0013_4_14 : evaluate ⟨17,2,2⟩ ⟨6,1,1⟩ plan0013 4 14 = true := by decide +kernel
theorem block0013_4_15 : evaluate ⟨17,2,2⟩ ⟨6,1,1⟩ plan0013 4 15 = true := by decide +kernel
theorem block0023_1_0 : evaluate ⟨17,2,2⟩ ⟨12,2,2⟩ plan0023 1 0 = true := by decide +kernel
theorem block0023_2_2 : evaluate ⟨17,2,2⟩ ⟨12,2,2⟩ plan0023 2 2 = true := by decide +kernel
theorem block0023_2_3 : evaluate ⟨17,2,2⟩ ⟨12,2,2⟩ plan0023 2 3 = true := by decide +kernel
theorem block0024_1_0 : evaluate ⟨17,2,2⟩ ⟨7,1,1⟩ plan0024 1 0 = true := by decide +kernel
theorem block0024_4_8 : evaluate ⟨17,2,2⟩ ⟨7,1,1⟩ plan0024 4 8 = true := by decide +kernel
theorem block0024_4_9 : evaluate ⟨17,2,2⟩ ⟨7,1,1⟩ plan0024 4 9 = true := by decide +kernel
theorem block0024_4_10 : evaluate ⟨17,2,2⟩ ⟨7,1,1⟩ plan0024 4 10 = true := by decide +kernel
theorem block0024_4_11 : evaluate ⟨17,2,2⟩ ⟨7,1,1⟩ plan0024 4 11 = true := by decide +kernel
theorem block0024_4_12 : evaluate ⟨17,2,2⟩ ⟨7,1,1⟩ plan0024 4 12 = true := by decide +kernel
theorem block0024_4_13 : evaluate ⟨17,2,2⟩ ⟨7,1,1⟩ plan0024 4 13 = true := by decide +kernel
theorem block0024_4_14 : evaluate ⟨17,2,2⟩ ⟨7,1,1⟩ plan0024 4 14 = true := by decide +kernel
theorem block0024_4_15 : evaluate ⟨17,2,2⟩ ⟨7,1,1⟩ plan0024 4 15 = true := by decide +kernel
theorem block0033_1_0 : evaluate ⟨17,2,2⟩ ⟨11,2,2⟩ plan0033 1 0 = true := by decide +kernel
theorem block0033_2_2 : evaluate ⟨17,2,2⟩ ⟨11,2,2⟩ plan0033 2 2 = true := by decide +kernel
theorem block0033_2_3 : evaluate ⟨17,2,2⟩ ⟨11,2,2⟩ plan0033 2 3 = true := by decide +kernel
theorem block0034_1_0 : evaluate ⟨17,2,2⟩ ⟨8,1,1⟩ plan0034 1 0 = true := by decide +kernel
theorem block0034_4_8 : evaluate ⟨17,2,2⟩ ⟨8,1,1⟩ plan0034 4 8 = true := by decide +kernel
theorem block0034_4_9 : evaluate ⟨17,2,2⟩ ⟨8,1,1⟩ plan0034 4 9 = true := by decide +kernel
theorem block0034_4_10 : evaluate ⟨17,2,2⟩ ⟨8,1,1⟩ plan0034 4 10 = true := by decide +kernel
theorem block0034_4_11 : evaluate ⟨17,2,2⟩ ⟨8,1,1⟩ plan0034 4 11 = true := by decide +kernel
theorem block0034_4_12 : evaluate ⟨17,2,2⟩ ⟨8,1,1⟩ plan0034 4 12 = true := by decide +kernel
theorem block0034_4_13 : evaluate ⟨17,2,2⟩ ⟨8,1,1⟩ plan0034 4 13 = true := by decide +kernel

end Diffraction.Enumeration.Checks
