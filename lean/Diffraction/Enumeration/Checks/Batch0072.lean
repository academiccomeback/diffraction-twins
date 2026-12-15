import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (6, 9, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0301_7_121 : evaluate ⟨6,9,1⟩ ⟨5,7,1⟩ plan0301 7 121 = true := by decide +kernel
theorem block0301_6_61 : evaluate ⟨6,9,1⟩ ⟨5,7,1⟩ plan0301 6 61 = true := by decide +kernel
theorem block0301_5_31 : evaluate ⟨6,9,1⟩ ⟨5,7,1⟩ plan0301 5 31 = true := by decide +kernel
theorem block0398_0_0 : evaluate ⟨6,9,1⟩ ⟨6,6,1⟩ plan0398 0 0 = true := by decide +kernel
theorem block0460_8_0 : evaluate ⟨6,9,1⟩ ⟨3,4,1⟩ plan0460 8 0 = true := by decide +kernel
theorem block0460_9_2 : evaluate ⟨6,9,1⟩ ⟨3,4,1⟩ plan0460 9 2 = true := by decide +kernel
theorem block0460_9_3 : evaluate ⟨6,9,1⟩ ⟨3,4,1⟩ plan0460 9 3 = true := by decide +kernel
theorem block0460_9_4 : evaluate ⟨6,9,1⟩ ⟨3,4,1⟩ plan0460 9 4 = true := by decide +kernel
theorem block0460_9_5 : evaluate ⟨6,9,1⟩ ⟨3,4,1⟩ plan0460 9 5 = true := by decide +kernel
theorem block0460_8_3 : evaluate ⟨6,9,1⟩ ⟨3,4,1⟩ plan0460 8 3 = true := by decide +kernel
theorem block0460_7_2 : evaluate ⟨6,9,1⟩ ⟨3,4,1⟩ plan0460 7 2 = true := by decide +kernel
theorem block0460_7_3 : evaluate ⟨6,9,1⟩ ⟨3,4,1⟩ plan0460 7 3 = true := by decide +kernel
theorem block0460_7_4 : evaluate ⟨6,9,1⟩ ⟨3,4,1⟩ plan0460 7 4 = true := by decide +kernel
theorem block0460_7_5 : evaluate ⟨6,9,1⟩ ⟨3,4,1⟩ plan0460 7 5 = true := by decide +kernel
theorem block0460_7_6 : evaluate ⟨6,9,1⟩ ⟨3,4,1⟩ plan0460 7 6 = true := by decide +kernel
theorem block0460_7_7 : evaluate ⟨6,9,1⟩ ⟨3,4,1⟩ plan0460 7 7 = true := by decide +kernel
theorem block0460_8_16 : evaluate ⟨6,9,1⟩ ⟨3,4,1⟩ plan0460 8 16 = true := by decide +kernel
theorem block0460_9_34 : evaluate ⟨6,9,1⟩ ⟨3,4,1⟩ plan0460 9 34 = true := by decide +kernel
theorem block0460_9_35 : evaluate ⟨6,9,1⟩ ⟨3,4,1⟩ plan0460 9 35 = true := by decide +kernel
theorem block0460_9_36 : evaluate ⟨6,9,1⟩ ⟨3,4,1⟩ plan0460 9 36 = true := by decide +kernel
theorem block0460_9_37 : evaluate ⟨6,9,1⟩ ⟨3,4,1⟩ plan0460 9 37 = true := by decide +kernel
theorem block0460_9_38 : evaluate ⟨6,9,1⟩ ⟨3,4,1⟩ plan0460 9 38 = true := by decide +kernel
theorem block0460_9_39 : evaluate ⟨6,9,1⟩ ⟨3,4,1⟩ plan0460 9 39 = true := by decide +kernel
theorem block0460_7_10 : evaluate ⟨6,9,1⟩ ⟨3,4,1⟩ plan0460 7 10 = true := by decide +kernel
theorem block0460_7_11 : evaluate ⟨6,9,1⟩ ⟨3,4,1⟩ plan0460 7 11 = true := by decide +kernel
theorem block0460_7_12 : evaluate ⟨6,9,1⟩ ⟨3,4,1⟩ plan0460 7 12 = true := by decide +kernel

end Diffraction.Enumeration.Checks
