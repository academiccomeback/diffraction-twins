import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (4, 6, 3). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0370_0_0 : evaluate ⟨4,6,3⟩ ⟨3,5,3⟩ plan0370 0 0 = true := by decide +kernel
theorem block0385_1_0 : evaluate ⟨4,6,3⟩ ⟨3,2,1⟩ plan0385 1 0 = true := by decide +kernel
theorem block0385_1_1 : evaluate ⟨4,6,3⟩ ⟨3,2,1⟩ plan0385 1 1 = true := by decide +kernel
theorem block0386_0_0 : evaluate ⟨4,6,3⟩ ⟨4,5,2⟩ plan0386 0 0 = true := by decide +kernel
theorem block0614_0_0 : evaluate ⟨4,6,3⟩ ⟨4,3,3⟩ plan0614 0 0 = true := by decide +kernel
theorem block0719_0_0 : evaluate ⟨4,6,3⟩ ⟨3,4,3⟩ plan0719 0 0 = true := by decide +kernel
theorem block0746_0_0 : evaluate ⟨4,6,3⟩ ⟨3,3,1⟩ plan0746 0 0 = true := by decide +kernel
theorem block0747_0_0 : evaluate ⟨4,6,3⟩ ⟨4,4,2⟩ plan0747 0 0 = true := by decide +kernel
theorem block0832_0_0 : evaluate ⟨4,6,3⟩ ⟨3,2,2⟩ plan0832 0 0 = true := by decide +kernel
theorem block0833_5_0 : evaluate ⟨4,6,3⟩ ⟨3,3,2⟩ plan0833 5 0 = true := by decide +kernel
theorem block0833_6_2 : evaluate ⟨4,6,3⟩ ⟨3,3,2⟩ plan0833 6 2 = true := by decide +kernel
theorem block0833_6_3 : evaluate ⟨4,6,3⟩ ⟨3,3,2⟩ plan0833 6 3 = true := by decide +kernel
theorem block0833_5_2 : evaluate ⟨4,6,3⟩ ⟨3,3,2⟩ plan0833 5 2 = true := by decide +kernel
theorem block0833_5_3 : evaluate ⟨4,6,3⟩ ⟨3,3,2⟩ plan0833 5 3 = true := by decide +kernel
theorem block0833_5_4 : evaluate ⟨4,6,3⟩ ⟨3,3,2⟩ plan0833 5 4 = true := by decide +kernel
theorem block0833_5_5 : evaluate ⟨4,6,3⟩ ⟨3,3,2⟩ plan0833 5 5 = true := by decide +kernel
theorem block0833_5_6 : evaluate ⟨4,6,3⟩ ⟨3,3,2⟩ plan0833 5 6 = true := by decide +kernel
theorem block0833_5_7 : evaluate ⟨4,6,3⟩ ⟨3,3,2⟩ plan0833 5 7 = true := by decide +kernel
theorem block0833_5_8 : evaluate ⟨4,6,3⟩ ⟨3,3,2⟩ plan0833 5 8 = true := by decide +kernel
theorem block0833_5_9 : evaluate ⟨4,6,3⟩ ⟨3,3,2⟩ plan0833 5 9 = true := by decide +kernel
theorem block0833_6_20 : evaluate ⟨4,6,3⟩ ⟨3,3,2⟩ plan0833 6 20 = true := by decide +kernel
theorem block0833_6_21 : evaluate ⟨4,6,3⟩ ⟨3,3,2⟩ plan0833 6 21 = true := by decide +kernel
theorem block0833_5_11 : evaluate ⟨4,6,3⟩ ⟨3,3,2⟩ plan0833 5 11 = true := by decide +kernel
theorem block0833_6_24 : evaluate ⟨4,6,3⟩ ⟨3,3,2⟩ plan0833 6 24 = true := by decide +kernel
theorem block0833_6_25 : evaluate ⟨4,6,3⟩ ⟨3,3,2⟩ plan0833 6 25 = true := by decide +kernel
theorem block0833_5_13 : evaluate ⟨4,6,3⟩ ⟨3,3,2⟩ plan0833 5 13 = true := by decide +kernel

end Diffraction.Enumeration.Checks
