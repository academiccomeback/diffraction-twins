import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (7, 3, 3). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0142_1_0 : evaluate ⟨7,3,3⟩ ⟨4,1,1⟩ plan0142 1 0 = true := by decide +kernel
theorem block0142_2_2 : evaluate ⟨7,3,3⟩ ⟨4,1,1⟩ plan0142 2 2 = true := by decide +kernel
theorem block0142_2_3 : evaluate ⟨7,3,3⟩ ⟨4,1,1⟩ plan0142 2 3 = true := by decide +kernel
theorem block0379_0_0 : evaluate ⟨7,3,3⟩ ⟨6,2,3⟩ plan0379 0 0 = true := by decide +kernel
theorem block0380_0_0 : evaluate ⟨7,3,3⟩ ⟨6,3,2⟩ plan0380 0 0 = true := by decide +kernel
theorem block0388_0_0 : evaluate ⟨7,3,3⟩ ⟨3,1,2⟩ plan0388 0 0 = true := by decide +kernel
theorem block0389_0_0 : evaluate ⟨7,3,3⟩ ⟨3,2,1⟩ plan0389 0 0 = true := by decide +kernel
theorem block0613_0_0 : evaluate ⟨7,3,3⟩ ⟨4,3,3⟩ plan0613 0 0 = true := by decide +kernel
theorem block0615_0_0 : evaluate ⟨7,3,3⟩ ⟨5,1,1⟩ plan0615 0 0 = true := by decide +kernel
theorem block0739_0_0 : evaluate ⟨7,3,3⟩ ⟨5,2,3⟩ plan0739 0 0 = true := by decide +kernel
theorem block0740_0_0 : evaluate ⟨7,3,3⟩ ⟨5,3,2⟩ plan0740 0 0 = true := by decide +kernel
theorem block0751_0_0 : evaluate ⟨7,3,3⟩ ⟨4,1,2⟩ plan0751 0 0 = true := by decide +kernel
theorem block0752_0_0 : evaluate ⟨7,3,3⟩ ⟨4,2,1⟩ plan0752 0 0 = true := by decide +kernel
theorem block0861_2_0 : evaluate ⟨7,3,3⟩ ⟨3,2,2⟩ plan0861 2 0 = true := by decide +kernel
theorem block0861_3_2 : evaluate ⟨7,3,3⟩ ⟨3,2,2⟩ plan0861 3 2 = true := by decide +kernel
theorem block0861_3_3 : evaluate ⟨7,3,3⟩ ⟨3,2,2⟩ plan0861 3 3 = true := by decide +kernel
theorem block0861_3_4 : evaluate ⟨7,3,3⟩ ⟨3,2,2⟩ plan0861 3 4 = true := by decide +kernel
theorem block0861_3_5 : evaluate ⟨7,3,3⟩ ⟨3,2,2⟩ plan0861 3 5 = true := by decide +kernel
theorem block0861_3_6 : evaluate ⟨7,3,3⟩ ⟨3,2,2⟩ plan0861 3 6 = true := by decide +kernel
theorem block0861_3_7 : evaluate ⟨7,3,3⟩ ⟨3,2,2⟩ plan0861 3 7 = true := by decide +kernel
theorem block0862_5_0 : evaluate ⟨7,3,3⟩ ⟨4,2,2⟩ plan0862 5 0 = true := by decide +kernel
theorem block0862_6_2 : evaluate ⟨7,3,3⟩ ⟨4,2,2⟩ plan0862 6 2 = true := by decide +kernel
theorem block0862_6_3 : evaluate ⟨7,3,3⟩ ⟨4,2,2⟩ plan0862 6 3 = true := by decide +kernel
theorem block0862_5_2 : evaluate ⟨7,3,3⟩ ⟨4,2,2⟩ plan0862 5 2 = true := by decide +kernel
theorem block0862_6_6 : evaluate ⟨7,3,3⟩ ⟨4,2,2⟩ plan0862 6 6 = true := by decide +kernel
theorem block0862_6_7 : evaluate ⟨7,3,3⟩ ⟨4,2,2⟩ plan0862 6 7 = true := by decide +kernel

end Diffraction.Enumeration.Checks
