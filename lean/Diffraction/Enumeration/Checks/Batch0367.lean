import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (6, 4, 3). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0750_0_0 : evaluate ⟨6,4,3⟩ ⟨4,4,2⟩ plan0750 0 0 = true := by decide +kernel
theorem block0759_1_0 : evaluate ⟨6,4,3⟩ ⟨4,1,2⟩ plan0759 1 0 = true := by decide +kernel
theorem block0759_2_2 : evaluate ⟨6,4,3⟩ ⟨4,1,2⟩ plan0759 2 2 = true := by decide +kernel
theorem block0759_2_3 : evaluate ⟨6,4,3⟩ ⟨4,1,2⟩ plan0759 2 3 = true := by decide +kernel
theorem block0853_5_0 : evaluate ⟨6,4,3⟩ ⟨3,3,2⟩ plan0853 5 0 = true := by decide +kernel
theorem block0853_6_2 : evaluate ⟨6,4,3⟩ ⟨3,3,2⟩ plan0853 6 2 = true := by decide +kernel
theorem block0853_7_6 : evaluate ⟨6,4,3⟩ ⟨3,3,2⟩ plan0853 7 6 = true := by decide +kernel
theorem block0853_7_7 : evaluate ⟨6,4,3⟩ ⟨3,3,2⟩ plan0853 7 7 = true := by decide +kernel
theorem block0853_6_4 : evaluate ⟨6,4,3⟩ ⟨3,3,2⟩ plan0853 6 4 = true := by decide +kernel
theorem block0853_6_5 : evaluate ⟨6,4,3⟩ ⟨3,3,2⟩ plan0853 6 5 = true := by decide +kernel
theorem block0853_7_12 : evaluate ⟨6,4,3⟩ ⟨3,3,2⟩ plan0853 7 12 = true := by decide +kernel
theorem block0853_7_13 : evaluate ⟨6,4,3⟩ ⟨3,3,2⟩ plan0853 7 13 = true := by decide +kernel
theorem block0853_7_14 : evaluate ⟨6,4,3⟩ ⟨3,3,2⟩ plan0853 7 14 = true := by decide +kernel
theorem block0853_7_15 : evaluate ⟨6,4,3⟩ ⟨3,3,2⟩ plan0853 7 15 = true := by decide +kernel
theorem block0853_6_8 : evaluate ⟨6,4,3⟩ ⟨3,3,2⟩ plan0853 6 8 = true := by decide +kernel
theorem block0853_7_18 : evaluate ⟨6,4,3⟩ ⟨3,3,2⟩ plan0853 7 18 = true := by decide +kernel
theorem block0853_7_19 : evaluate ⟨6,4,3⟩ ⟨3,3,2⟩ plan0853 7 19 = true := by decide +kernel
theorem block0853_6_10 : evaluate ⟨6,4,3⟩ ⟨3,3,2⟩ plan0853 6 10 = true := by decide +kernel
theorem block0853_7_22 : evaluate ⟨6,4,3⟩ ⟨3,3,2⟩ plan0853 7 22 = true := by decide +kernel
theorem block0853_7_23 : evaluate ⟨6,4,3⟩ ⟨3,3,2⟩ plan0853 7 23 = true := by decide +kernel
theorem block0853_7_24 : evaluate ⟨6,4,3⟩ ⟨3,3,2⟩ plan0853 7 24 = true := by decide +kernel
theorem block0853_7_25 : evaluate ⟨6,4,3⟩ ⟨3,3,2⟩ plan0853 7 25 = true := by decide +kernel
theorem block0853_7_26 : evaluate ⟨6,4,3⟩ ⟨3,3,2⟩ plan0853 7 26 = true := by decide +kernel

end Diffraction.Enumeration.Checks
