import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (8, 3, 3). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0548_2_0 : evaluate ⟨8,3,3⟩ ⟨5,1,2⟩ plan0548 2 0 = true := by decide +kernel
theorem block0548_2_1 : evaluate ⟨8,3,3⟩ ⟨5,1,2⟩ plan0548 2 1 = true := by decide +kernel
theorem block0548_3_4 : evaluate ⟨8,3,3⟩ ⟨5,1,2⟩ plan0548 3 4 = true := by decide +kernel
theorem block0548_3_5 : evaluate ⟨8,3,3⟩ ⟨5,1,2⟩ plan0548 3 5 = true := by decide +kernel
theorem block0548_3_6 : evaluate ⟨8,3,3⟩ ⟨5,1,2⟩ plan0548 3 6 = true := by decide +kernel
theorem block0548_3_7 : evaluate ⟨8,3,3⟩ ⟨5,1,2⟩ plan0548 3 7 = true := by decide +kernel
theorem block0549_2_0 : evaluate ⟨8,3,3⟩ ⟨5,2,1⟩ plan0549 2 0 = true := by decide +kernel
theorem block0549_2_1 : evaluate ⟨8,3,3⟩ ⟨5,2,1⟩ plan0549 2 1 = true := by decide +kernel
theorem block0549_3_4 : evaluate ⟨8,3,3⟩ ⟨5,2,1⟩ plan0549 3 4 = true := by decide +kernel
theorem block0549_3_5 : evaluate ⟨8,3,3⟩ ⟨5,2,1⟩ plan0549 3 5 = true := by decide +kernel
theorem block0549_3_6 : evaluate ⟨8,3,3⟩ ⟨5,2,1⟩ plan0549 3 6 = true := by decide +kernel
theorem block0549_3_7 : evaluate ⟨8,3,3⟩ ⟨5,2,1⟩ plan0549 3 7 = true := by decide +kernel
theorem block0566_0_0 : evaluate ⟨8,3,3⟩ ⟨4,3,3⟩ plan0566 0 0 = true := by decide +kernel
theorem block0567_1_0 : evaluate ⟨8,3,3⟩ ⟨6,1,1⟩ plan0567 1 0 = true := by decide +kernel
theorem block0567_4_8 : evaluate ⟨8,3,3⟩ ⟨6,1,1⟩ plan0567 4 8 = true := by decide +kernel
theorem block0567_5_18 : evaluate ⟨8,3,3⟩ ⟨6,1,1⟩ plan0567 5 18 = true := by decide +kernel
theorem block0567_5_19 : evaluate ⟨8,3,3⟩ ⟨6,1,1⟩ plan0567 5 19 = true := by decide +kernel
theorem block0567_5_20 : evaluate ⟨8,3,3⟩ ⟨6,1,1⟩ plan0567 5 20 = true := by decide +kernel
theorem block0567_5_21 : evaluate ⟨8,3,3⟩ ⟨6,1,1⟩ plan0567 5 21 = true := by decide +kernel
theorem block0567_4_11 : evaluate ⟨8,3,3⟩ ⟨6,1,1⟩ plan0567 4 11 = true := by decide +kernel
theorem block0567_4_12 : evaluate ⟨8,3,3⟩ ⟨6,1,1⟩ plan0567 4 12 = true := by decide +kernel
theorem block0567_5_26 : evaluate ⟨8,3,3⟩ ⟨6,1,1⟩ plan0567 5 26 = true := by decide +kernel
theorem block0567_5_27 : evaluate ⟨8,3,3⟩ ⟨6,1,1⟩ plan0567 5 27 = true := by decide +kernel
theorem block0567_5_28 : evaluate ⟨8,3,3⟩ ⟨6,1,1⟩ plan0567 5 28 = true := by decide +kernel
theorem block0567_5_29 : evaluate ⟨8,3,3⟩ ⟨6,1,1⟩ plan0567 5 29 = true := by decide +kernel
theorem block0567_4_15 : evaluate ⟨8,3,3⟩ ⟨6,1,1⟩ plan0567 4 15 = true := by decide +kernel
theorem block0568_0_0 : evaluate ⟨8,3,3⟩ ⟨8,2,2⟩ plan0568 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
