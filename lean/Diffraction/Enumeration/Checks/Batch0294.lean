import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (7, 5, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0244_4_14 : evaluate ⟨7,5,2⟩ ⟨3,3,1⟩ plan0244 4 14 = true := by decide +kernel
theorem block0244_4_15 : evaluate ⟨7,5,2⟩ ⟨3,3,1⟩ plan0244 4 15 = true := by decide +kernel
theorem block0405_0_0 : evaluate ⟨7,5,2⟩ ⟨4,5,2⟩ plan0405 0 0 = true := by decide +kernel
theorem block0407_0_0 : evaluate ⟨7,5,2⟩ ⟨5,1,1⟩ plan0407 0 0 = true := by decide +kernel
theorem block0427_1_0 : evaluate ⟨7,5,2⟩ ⟨5,3,2⟩ plan0427 1 0 = true := by decide +kernel
theorem block0427_2_2 : evaluate ⟨7,5,2⟩ ⟨5,3,2⟩ plan0427 2 2 = true := by decide +kernel
theorem block0427_2_3 : evaluate ⟨7,5,2⟩ ⟨5,3,2⟩ plan0427 2 3 = true := by decide +kernel
theorem block0430_5_0 : evaluate ⟨7,5,2⟩ ⟨4,3,1⟩ plan0430 5 0 = true := by decide +kernel
theorem block0430_5_1 : evaluate ⟨7,5,2⟩ ⟨4,3,1⟩ plan0430 5 1 = true := by decide +kernel
theorem block0430_6_4 : evaluate ⟨7,5,2⟩ ⟨4,3,1⟩ plan0430 6 4 = true := by decide +kernel
theorem block0430_6_5 : evaluate ⟨7,5,2⟩ ⟨4,3,1⟩ plan0430 6 5 = true := by decide +kernel
theorem block0430_6_6 : evaluate ⟨7,5,2⟩ ⟨4,3,1⟩ plan0430 6 6 = true := by decide +kernel
theorem block0430_6_7 : evaluate ⟨7,5,2⟩ ⟨4,3,1⟩ plan0430 6 7 = true := by decide +kernel
theorem block0430_5_4 : evaluate ⟨7,5,2⟩ ⟨4,3,1⟩ plan0430 5 4 = true := by decide +kernel
theorem block0430_5_5 : evaluate ⟨7,5,2⟩ ⟨4,3,1⟩ plan0430 5 5 = true := by decide +kernel
theorem block0430_6_12 : evaluate ⟨7,5,2⟩ ⟨4,3,1⟩ plan0430 6 12 = true := by decide +kernel
theorem block0430_6_13 : evaluate ⟨7,5,2⟩ ⟨4,3,1⟩ plan0430 6 13 = true := by decide +kernel
theorem block0430_6_14 : evaluate ⟨7,5,2⟩ ⟨4,3,1⟩ plan0430 6 14 = true := by decide +kernel
theorem block0430_6_15 : evaluate ⟨7,5,2⟩ ⟨4,3,1⟩ plan0430 6 15 = true := by decide +kernel
theorem block0430_5_8 : evaluate ⟨7,5,2⟩ ⟨4,3,1⟩ plan0430 5 8 = true := by decide +kernel
theorem block0430_5_9 : evaluate ⟨7,5,2⟩ ⟨4,3,1⟩ plan0430 5 9 = true := by decide +kernel
theorem block0430_6_20 : evaluate ⟨7,5,2⟩ ⟨4,3,1⟩ plan0430 6 20 = true := by decide +kernel

end Diffraction.Enumeration.Checks
