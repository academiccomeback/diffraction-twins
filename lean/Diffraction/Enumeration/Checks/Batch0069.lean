import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (6, 9, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0300_6_8 : evaluate ⟨6,9,1⟩ ⟨3,3,1⟩ plan0300 6 8 = true := by decide +kernel
theorem block0300_6_9 : evaluate ⟨6,9,1⟩ ⟨3,3,1⟩ plan0300 6 9 = true := by decide +kernel
theorem block0300_5_5 : evaluate ⟨6,9,1⟩ ⟨3,3,1⟩ plan0300 5 5 = true := by decide +kernel
theorem block0300_4_3 : evaluate ⟨6,9,1⟩ ⟨3,3,1⟩ plan0300 4 3 = true := by decide +kernel
theorem block0300_6_16 : evaluate ⟨6,9,1⟩ ⟨3,3,1⟩ plan0300 6 16 = true := by decide +kernel
theorem block0300_6_17 : evaluate ⟨6,9,1⟩ ⟨3,3,1⟩ plan0300 6 17 = true := by decide +kernel
theorem block0300_5_9 : evaluate ⟨6,9,1⟩ ⟨3,3,1⟩ plan0300 5 9 = true := by decide +kernel
theorem block0300_6_20 : evaluate ⟨6,9,1⟩ ⟨3,3,1⟩ plan0300 6 20 = true := by decide +kernel
theorem block0300_6_21 : evaluate ⟨6,9,1⟩ ⟨3,3,1⟩ plan0300 6 21 = true := by decide +kernel
theorem block0300_5_11 : evaluate ⟨6,9,1⟩ ⟨3,3,1⟩ plan0300 5 11 = true := by decide +kernel
theorem block0300_7_48 : evaluate ⟨6,9,1⟩ ⟨3,3,1⟩ plan0300 7 48 = true := by decide +kernel
theorem block0300_7_49 : evaluate ⟨6,9,1⟩ ⟨3,3,1⟩ plan0300 7 49 = true := by decide +kernel
theorem block0300_6_25 : evaluate ⟨6,9,1⟩ ⟨3,3,1⟩ plan0300 6 25 = true := by decide +kernel
theorem block0300_5_13 : evaluate ⟨6,9,1⟩ ⟨3,3,1⟩ plan0300 5 13 = true := by decide +kernel
theorem block0300_4_7 : evaluate ⟨6,9,1⟩ ⟨3,3,1⟩ plan0300 4 7 = true := by decide +kernel
theorem block0300_6_32 : evaluate ⟨6,9,1⟩ ⟨3,3,1⟩ plan0300 6 32 = true := by decide +kernel
theorem block0300_6_33 : evaluate ⟨6,9,1⟩ ⟨3,3,1⟩ plan0300 6 33 = true := by decide +kernel
theorem block0300_5_17 : evaluate ⟨6,9,1⟩ ⟨3,3,1⟩ plan0300 5 17 = true := by decide +kernel
theorem block0300_7_72 : evaluate ⟨6,9,1⟩ ⟨3,3,1⟩ plan0300 7 72 = true := by decide +kernel
theorem block0300_7_73 : evaluate ⟨6,9,1⟩ ⟨3,3,1⟩ plan0300 7 73 = true := by decide +kernel
theorem block0300_6_37 : evaluate ⟨6,9,1⟩ ⟨3,3,1⟩ plan0300 6 37 = true := by decide +kernel
theorem block0300_5_19 : evaluate ⟨6,9,1⟩ ⟨3,3,1⟩ plan0300 5 19 = true := by decide +kernel
theorem block0300_6_40 : evaluate ⟨6,9,1⟩ ⟨3,3,1⟩ plan0300 6 40 = true := by decide +kernel
theorem block0300_6_41 : evaluate ⟨6,9,1⟩ ⟨3,3,1⟩ plan0300 6 41 = true := by decide +kernel
theorem block0300_5_21 : evaluate ⟨6,9,1⟩ ⟨3,3,1⟩ plan0300 5 21 = true := by decide +kernel
theorem block0300_4_11 : evaluate ⟨6,9,1⟩ ⟨3,3,1⟩ plan0300 4 11 = true := by decide +kernel

end Diffraction.Enumeration.Checks
