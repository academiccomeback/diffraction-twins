import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (6, 4, 3). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0143_7_100 : evaluate ⟨6,4,3⟩ ⟨4,1,1⟩ plan0143 7 100 = true := by decide +kernel
theorem block0143_7_101 : evaluate ⟨6,4,3⟩ ⟨4,1,1⟩ plan0143 7 101 = true := by decide +kernel
theorem block0143_6_51 : evaluate ⟨6,4,3⟩ ⟨4,1,1⟩ plan0143 6 51 = true := by decide +kernel
theorem block0143_7_104 : evaluate ⟨6,4,3⟩ ⟨4,1,1⟩ plan0143 7 104 = true := by decide +kernel
theorem block0143_7_105 : evaluate ⟨6,4,3⟩ ⟨4,1,1⟩ plan0143 7 105 = true := by decide +kernel
theorem block0143_6_53 : evaluate ⟨6,4,3⟩ ⟨4,1,1⟩ plan0143 6 53 = true := by decide +kernel
theorem block0143_5_27 : evaluate ⟨6,4,3⟩ ⟨4,1,1⟩ plan0143 5 27 = true := by decide +kernel
theorem block0143_3_7 : evaluate ⟨6,4,3⟩ ⟨4,1,1⟩ plan0143 3 7 = true := by decide +kernel
theorem block0267_1_0 : evaluate ⟨6,4,3⟩ ⟨5,4,2⟩ plan0267 1 0 = true := by decide +kernel
theorem block0267_2_2 : evaluate ⟨6,4,3⟩ ⟨5,4,2⟩ plan0267 2 2 = true := by decide +kernel
theorem block0267_2_3 : evaluate ⟨6,4,3⟩ ⟨5,4,2⟩ plan0267 2 3 = true := by decide +kernel
theorem block0272_3_0 : evaluate ⟨6,4,3⟩ ⟨3,1,2⟩ plan0272 3 0 = true := by decide +kernel
theorem block0272_4_2 : evaluate ⟨6,4,3⟩ ⟨3,1,2⟩ plan0272 4 2 = true := by decide +kernel
theorem block0272_5_6 : evaluate ⟨6,4,3⟩ ⟨3,1,2⟩ plan0272 5 6 = true := by decide +kernel
theorem block0272_5_7 : evaluate ⟨6,4,3⟩ ⟨3,1,2⟩ plan0272 5 7 = true := by decide +kernel
theorem block0272_2_1 : evaluate ⟨6,4,3⟩ ⟨3,1,2⟩ plan0272 2 1 = true := by decide +kernel
theorem block0272_2_2 : evaluate ⟨6,4,3⟩ ⟨3,1,2⟩ plan0272 2 2 = true := by decide +kernel
theorem block0272_6_48 : evaluate ⟨6,4,3⟩ ⟨3,1,2⟩ plan0272 6 48 = true := by decide +kernel
theorem block0272_6_49 : evaluate ⟨6,4,3⟩ ⟨3,1,2⟩ plan0272 6 49 = true := by decide +kernel
theorem block0272_5_25 : evaluate ⟨6,4,3⟩ ⟨3,1,2⟩ plan0272 5 25 = true := by decide +kernel
theorem block0272_4_13 : evaluate ⟨6,4,3⟩ ⟨3,1,2⟩ plan0272 4 13 = true := by decide +kernel
theorem block0272_3_7 : evaluate ⟨6,4,3⟩ ⟨3,1,2⟩ plan0272 3 7 = true := by decide +kernel
theorem block0397_0_0 : evaluate ⟨6,4,3⟩ ⟨6,3,2⟩ plan0397 0 0 = true := by decide +kernel
theorem block0433_1_0 : evaluate ⟨6,4,3⟩ ⟨4,3,3⟩ plan0433 1 0 = true := by decide +kernel
theorem block0433_2_2 : evaluate ⟨6,4,3⟩ ⟨4,3,3⟩ plan0433 2 2 = true := by decide +kernel
theorem block0433_2_3 : evaluate ⟨6,4,3⟩ ⟨4,3,3⟩ plan0433 2 3 = true := by decide +kernel
theorem block0440_4_0 : evaluate ⟨6,4,3⟩ ⟨4,2,1⟩ plan0440 4 0 = true := by decide +kernel
theorem block0440_6_4 : evaluate ⟨6,4,3⟩ ⟨4,2,1⟩ plan0440 6 4 = true := by decide +kernel
theorem block0440_7_10 : evaluate ⟨6,4,3⟩ ⟨4,2,1⟩ plan0440 7 10 = true := by decide +kernel
theorem block0440_7_11 : evaluate ⟨6,4,3⟩ ⟨4,2,1⟩ plan0440 7 11 = true := by decide +kernel
theorem block0440_6_6 : evaluate ⟨6,4,3⟩ ⟨4,2,1⟩ plan0440 6 6 = true := by decide +kernel

end Diffraction.Enumeration.Checks
