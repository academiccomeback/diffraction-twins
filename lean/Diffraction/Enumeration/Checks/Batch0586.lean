import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (12, 3, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0102_3_2 : evaluate ⟨12,3,2⟩ ⟨5,2,1⟩ plan0102 3 2 = true := by decide +kernel
theorem block0102_3_3 : evaluate ⟨12,3,2⟩ ⟨5,2,1⟩ plan0102 3 3 = true := by decide +kernel
theorem block0102_5_16 : evaluate ⟨12,3,2⟩ ⟨5,2,1⟩ plan0102 5 16 = true := by decide +kernel
theorem block0102_5_17 : evaluate ⟨12,3,2⟩ ⟨5,2,1⟩ plan0102 5 17 = true := by decide +kernel
theorem block0102_5_18 : evaluate ⟨12,3,2⟩ ⟨5,2,1⟩ plan0102 5 18 = true := by decide +kernel
theorem block0102_5_19 : evaluate ⟨12,3,2⟩ ⟨5,2,1⟩ plan0102 5 19 = true := by decide +kernel
theorem block0102_5_20 : evaluate ⟨12,3,2⟩ ⟨5,2,1⟩ plan0102 5 20 = true := by decide +kernel
theorem block0102_5_21 : evaluate ⟨12,3,2⟩ ⟨5,2,1⟩ plan0102 5 21 = true := by decide +kernel
theorem block0102_4_11 : evaluate ⟨12,3,2⟩ ⟨5,2,1⟩ plan0102 4 11 = true := by decide +kernel
theorem block0102_5_24 : evaluate ⟨12,3,2⟩ ⟨5,2,1⟩ plan0102 5 24 = true := by decide +kernel
theorem block0102_5_25 : evaluate ⟨12,3,2⟩ ⟨5,2,1⟩ plan0102 5 25 = true := by decide +kernel
theorem block0102_4_13 : evaluate ⟨12,3,2⟩ ⟨5,2,1⟩ plan0102 4 13 = true := by decide +kernel
theorem block0102_5_28 : evaluate ⟨12,3,2⟩ ⟨5,2,1⟩ plan0102 5 28 = true := by decide +kernel
theorem block0102_5_29 : evaluate ⟨12,3,2⟩ ⟨5,2,1⟩ plan0102 5 29 = true := by decide +kernel
theorem block0102_5_30 : evaluate ⟨12,3,2⟩ ⟨5,2,1⟩ plan0102 5 30 = true := by decide +kernel
theorem block0102_5_31 : evaluate ⟨12,3,2⟩ ⟨5,2,1⟩ plan0102 5 31 = true := by decide +kernel
theorem block0150_1_0 : evaluate ⟨12,3,2⟩ ⟨8,2,2⟩ plan0150 1 0 = true := by decide +kernel
theorem block0150_2_2 : evaluate ⟨12,3,2⟩ ⟨8,2,2⟩ plan0150 2 2 = true := by decide +kernel
theorem block0150_2_3 : evaluate ⟨12,3,2⟩ ⟨8,2,2⟩ plan0150 2 3 = true := by decide +kernel
theorem block0152_4_0 : evaluate ⟨12,3,2⟩ ⟨6,2,1⟩ plan0152 4 0 = true := by decide +kernel
theorem block0152_4_1 : evaluate ⟨12,3,2⟩ ⟨6,2,1⟩ plan0152 4 1 = true := by decide +kernel
theorem block0152_4_2 : evaluate ⟨12,3,2⟩ ⟨6,2,1⟩ plan0152 4 2 = true := by decide +kernel

end Diffraction.Enumeration.Checks
