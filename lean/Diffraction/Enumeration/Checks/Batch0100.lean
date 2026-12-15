import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (6, 9, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0859_5_7 : evaluate ⟨6,9,1⟩ ⟨3,6,1⟩ plan0859 5 7 = true := by decide +kernel
theorem block0859_5_8 : evaluate ⟨6,9,1⟩ ⟨3,6,1⟩ plan0859 5 8 = true := by decide +kernel
theorem block0859_5_9 : evaluate ⟨6,9,1⟩ ⟨3,6,1⟩ plan0859 5 9 = true := by decide +kernel
theorem block0859_5_10 : evaluate ⟨6,9,1⟩ ⟨3,6,1⟩ plan0859 5 10 = true := by decide +kernel
theorem block0859_5_11 : evaluate ⟨6,9,1⟩ ⟨3,6,1⟩ plan0859 5 11 = true := by decide +kernel
theorem block0859_6_24 : evaluate ⟨6,9,1⟩ ⟨3,6,1⟩ plan0859 6 24 = true := by decide +kernel
theorem block0859_6_25 : evaluate ⟨6,9,1⟩ ⟨3,6,1⟩ plan0859 6 25 = true := by decide +kernel
theorem block0859_5_13 : evaluate ⟨6,9,1⟩ ⟨3,6,1⟩ plan0859 5 13 = true := by decide +kernel
theorem block0859_6_28 : evaluate ⟨6,9,1⟩ ⟨3,6,1⟩ plan0859 6 28 = true := by decide +kernel
theorem block0859_6_29 : evaluate ⟨6,9,1⟩ ⟨3,6,1⟩ plan0859 6 29 = true := by decide +kernel
theorem block0859_5_15 : evaluate ⟨6,9,1⟩ ⟨3,6,1⟩ plan0859 5 15 = true := by decide +kernel
theorem block0859_5_16 : evaluate ⟨6,9,1⟩ ⟨3,6,1⟩ plan0859 5 16 = true := by decide +kernel
theorem block0859_5_17 : evaluate ⟨6,9,1⟩ ⟨3,6,1⟩ plan0859 5 17 = true := by decide +kernel
theorem block0859_6_36 : evaluate ⟨6,9,1⟩ ⟨3,6,1⟩ plan0859 6 36 = true := by decide +kernel
theorem block0859_6_37 : evaluate ⟨6,9,1⟩ ⟨3,6,1⟩ plan0859 6 37 = true := by decide +kernel
theorem block0859_5_19 : evaluate ⟨6,9,1⟩ ⟨3,6,1⟩ plan0859 5 19 = true := by decide +kernel
theorem block0859_5_20 : evaluate ⟨6,9,1⟩ ⟨3,6,1⟩ plan0859 5 20 = true := by decide +kernel
theorem block0859_5_21 : evaluate ⟨6,9,1⟩ ⟨3,6,1⟩ plan0859 5 21 = true := by decide +kernel
theorem block0859_6_44 : evaluate ⟨6,9,1⟩ ⟨3,6,1⟩ plan0859 6 44 = true := by decide +kernel
theorem block0859_6_45 : evaluate ⟨6,9,1⟩ ⟨3,6,1⟩ plan0859 6 45 = true := by decide +kernel
theorem block0859_5_23 : evaluate ⟨6,9,1⟩ ⟨3,6,1⟩ plan0859 5 23 = true := by decide +kernel
theorem block0859_5_24 : evaluate ⟨6,9,1⟩ ⟨3,6,1⟩ plan0859 5 24 = true := by decide +kernel

end Diffraction.Enumeration.Checks
