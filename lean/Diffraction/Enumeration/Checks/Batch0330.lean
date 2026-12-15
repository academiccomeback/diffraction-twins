import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (6, 4, 3). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0440_6_7 : evaluate ⟨6,4,3⟩ ⟨4,2,1⟩ plan0440 6 7 = true := by decide +kernel
theorem block0440_4_2 : evaluate ⟨6,4,3⟩ ⟨4,2,1⟩ plan0440 4 2 = true := by decide +kernel
theorem block0440_5_6 : evaluate ⟨6,4,3⟩ ⟨4,2,1⟩ plan0440 5 6 = true := by decide +kernel
theorem block0440_5_7 : evaluate ⟨6,4,3⟩ ⟨4,2,1⟩ plan0440 5 7 = true := by decide +kernel
theorem block0440_4_4 : evaluate ⟨6,4,3⟩ ⟨4,2,1⟩ plan0440 4 4 = true := by decide +kernel
theorem block0440_7_40 : evaluate ⟨6,4,3⟩ ⟨4,2,1⟩ plan0440 7 40 = true := by decide +kernel
theorem block0440_7_41 : evaluate ⟨6,4,3⟩ ⟨4,2,1⟩ plan0440 7 41 = true := by decide +kernel
theorem block0440_6_21 : evaluate ⟨6,4,3⟩ ⟨4,2,1⟩ plan0440 6 21 = true := by decide +kernel
theorem block0440_5_11 : evaluate ⟨6,4,3⟩ ⟨4,2,1⟩ plan0440 5 11 = true := by decide +kernel
theorem block0440_3_3 : evaluate ⟨6,4,3⟩ ⟨4,2,1⟩ plan0440 3 3 = true := by decide +kernel
theorem block0440_5_16 : evaluate ⟨6,4,3⟩ ⟨4,2,1⟩ plan0440 5 16 = true := by decide +kernel
theorem block0440_7_68 : evaluate ⟨6,4,3⟩ ⟨4,2,1⟩ plan0440 7 68 = true := by decide +kernel
theorem block0440_7_69 : evaluate ⟨6,4,3⟩ ⟨4,2,1⟩ plan0440 7 69 = true := by decide +kernel
theorem block0440_6_35 : evaluate ⟨6,4,3⟩ ⟨4,2,1⟩ plan0440 6 35 = true := by decide +kernel
theorem block0440_4_9 : evaluate ⟨6,4,3⟩ ⟨4,2,1⟩ plan0440 4 9 = true := by decide +kernel
theorem block0440_7_80 : evaluate ⟨6,4,3⟩ ⟨4,2,1⟩ plan0440 7 80 = true := by decide +kernel
theorem block0440_7_81 : evaluate ⟨6,4,3⟩ ⟨4,2,1⟩ plan0440 7 81 = true := by decide +kernel
theorem block0440_6_41 : evaluate ⟨6,4,3⟩ ⟨4,2,1⟩ plan0440 6 41 = true := by decide +kernel
theorem block0440_5_21 : evaluate ⟨6,4,3⟩ ⟨4,2,1⟩ plan0440 5 21 = true := by decide +kernel
theorem block0440_4_11 : evaluate ⟨6,4,3⟩ ⟨4,2,1⟩ plan0440 4 11 = true := by decide +kernel
theorem block0440_5_24 : evaluate ⟨6,4,3⟩ ⟨4,2,1⟩ plan0440 5 24 = true := by decide +kernel
theorem block0440_5_25 : evaluate ⟨6,4,3⟩ ⟨4,2,1⟩ plan0440 5 25 = true := by decide +kernel
theorem block0440_4_13 : evaluate ⟨6,4,3⟩ ⟨4,2,1⟩ plan0440 4 13 = true := by decide +kernel
theorem block0440_4_14 : evaluate ⟨6,4,3⟩ ⟨4,2,1⟩ plan0440 4 14 = true := by decide +kernel
theorem block0440_4_15 : evaluate ⟨6,4,3⟩ ⟨4,2,1⟩ plan0440 4 15 = true := by decide +kernel

end Diffraction.Enumeration.Checks
