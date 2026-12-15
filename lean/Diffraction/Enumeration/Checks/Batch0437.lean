import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (6, 6, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0213_2_0 : evaluate ⟨6,6,2⟩ ⟨4,5,2⟩ plan0213 2 0 = true := by decide +kernel
theorem block0213_3_2 : evaluate ⟨6,6,2⟩ ⟨4,5,2⟩ plan0213 3 2 = true := by decide +kernel
theorem block0213_3_3 : evaluate ⟨6,6,2⟩ ⟨4,5,2⟩ plan0213 3 3 = true := by decide +kernel
theorem block0213_3_4 : evaluate ⟨6,6,2⟩ ⟨4,5,2⟩ plan0213 3 4 = true := by decide +kernel
theorem block0213_4_10 : evaluate ⟨6,6,2⟩ ⟨4,5,2⟩ plan0213 4 10 = true := by decide +kernel
theorem block0213_4_11 : evaluate ⟨6,6,2⟩ ⟨4,5,2⟩ plan0213 4 11 = true := by decide +kernel
theorem block0213_3_6 : evaluate ⟨6,6,2⟩ ⟨4,5,2⟩ plan0213 3 6 = true := by decide +kernel
theorem block0213_4_14 : evaluate ⟨6,6,2⟩ ⟨4,5,2⟩ plan0213 4 14 = true := by decide +kernel
theorem block0213_4_15 : evaluate ⟨6,6,2⟩ ⟨4,5,2⟩ plan0213 4 15 = true := by decide +kernel
theorem block0243_4_0 : evaluate ⟨6,6,2⟩ ⟨4,2,1⟩ plan0243 4 0 = true := by decide +kernel
theorem block0243_6_4 : evaluate ⟨6,6,2⟩ ⟨4,2,1⟩ plan0243 6 4 = true := by decide +kernel
theorem block0243_11_160 : evaluate ⟨6,6,2⟩ ⟨4,2,1⟩ plan0243 11 160 = true := by decide +kernel
theorem block0243_11_161 : evaluate ⟨6,6,2⟩ ⟨4,2,1⟩ plan0243 11 161 = true := by decide +kernel
theorem block0243_10_81 : evaluate ⟨6,6,2⟩ ⟨4,2,1⟩ plan0243 10 81 = true := by decide +kernel
theorem block0243_10_82 : evaluate ⟨6,6,2⟩ ⟨4,2,1⟩ plan0243 10 82 = true := by decide +kernel
theorem block0243_10_83 : evaluate ⟨6,6,2⟩ ⟨4,2,1⟩ plan0243 10 83 = true := by decide +kernel
theorem block0243_9_42 : evaluate ⟨6,6,2⟩ ⟨4,2,1⟩ plan0243 9 42 = true := by decide +kernel
theorem block0243_9_43 : evaluate ⟨6,6,2⟩ ⟨4,2,1⟩ plan0243 9 43 = true := by decide +kernel
theorem block0243_9_44 : evaluate ⟨6,6,2⟩ ⟨4,2,1⟩ plan0243 9 44 = true := by decide +kernel
theorem block0243_9_45 : evaluate ⟨6,6,2⟩ ⟨4,2,1⟩ plan0243 9 45 = true := by decide +kernel
theorem block0243_8_23 : evaluate ⟨6,6,2⟩ ⟨4,2,1⟩ plan0243 8 23 = true := by decide +kernel
theorem block0243_9_48 : evaluate ⟨6,6,2⟩ ⟨4,2,1⟩ plan0243 9 48 = true := by decide +kernel
theorem block0243_9_49 : evaluate ⟨6,6,2⟩ ⟨4,2,1⟩ plan0243 9 49 = true := by decide +kernel
theorem block0243_8_25 : evaluate ⟨6,6,2⟩ ⟨4,2,1⟩ plan0243 8 25 = true := by decide +kernel

end Diffraction.Enumeration.Checks
