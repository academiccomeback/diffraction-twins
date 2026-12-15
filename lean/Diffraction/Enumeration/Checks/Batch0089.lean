import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (6, 9, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0629_5_5 : evaluate ⟨6,9,1⟩ ⟨4,4,1⟩ plan0629 5 5 = true := by decide +kernel
theorem block0629_4_3 : evaluate ⟨6,9,1⟩ ⟨4,4,1⟩ plan0629 4 3 = true := by decide +kernel
theorem block0629_6_16 : evaluate ⟨6,9,1⟩ ⟨4,4,1⟩ plan0629 6 16 = true := by decide +kernel
theorem block0629_6_17 : evaluate ⟨6,9,1⟩ ⟨4,4,1⟩ plan0629 6 17 = true := by decide +kernel
theorem block0629_5_9 : evaluate ⟨6,9,1⟩ ⟨4,4,1⟩ plan0629 5 9 = true := by decide +kernel
theorem block0629_7_40 : evaluate ⟨6,9,1⟩ ⟨4,4,1⟩ plan0629 7 40 = true := by decide +kernel
theorem block0629_7_41 : evaluate ⟨6,9,1⟩ ⟨4,4,1⟩ plan0629 7 41 = true := by decide +kernel
theorem block0629_6_21 : evaluate ⟨6,9,1⟩ ⟨4,4,1⟩ plan0629 6 21 = true := by decide +kernel
theorem block0629_6_22 : evaluate ⟨6,9,1⟩ ⟨4,4,1⟩ plan0629 6 22 = true := by decide +kernel
theorem block0629_6_23 : evaluate ⟨6,9,1⟩ ⟨4,4,1⟩ plan0629 6 23 = true := by decide +kernel
theorem block0629_7_48 : evaluate ⟨6,9,1⟩ ⟨4,4,1⟩ plan0629 7 48 = true := by decide +kernel
theorem block0629_7_49 : evaluate ⟨6,9,1⟩ ⟨4,4,1⟩ plan0629 7 49 = true := by decide +kernel
theorem block0629_6_25 : evaluate ⟨6,9,1⟩ ⟨4,4,1⟩ plan0629 6 25 = true := by decide +kernel
theorem block0629_7_52 : evaluate ⟨6,9,1⟩ ⟨4,4,1⟩ plan0629 7 52 = true := by decide +kernel
theorem block0629_7_53 : evaluate ⟨6,9,1⟩ ⟨4,4,1⟩ plan0629 7 53 = true := by decide +kernel
theorem block0629_6_27 : evaluate ⟨6,9,1⟩ ⟨4,4,1⟩ plan0629 6 27 = true := by decide +kernel
theorem block0629_5_14 : evaluate ⟨6,9,1⟩ ⟨4,4,1⟩ plan0629 5 14 = true := by decide +kernel
theorem block0629_5_15 : evaluate ⟨6,9,1⟩ ⟨4,4,1⟩ plan0629 5 15 = true := by decide +kernel
theorem block0629_6_32 : evaluate ⟨6,9,1⟩ ⟨4,4,1⟩ plan0629 6 32 = true := by decide +kernel
theorem block0629_6_33 : evaluate ⟨6,9,1⟩ ⟨4,4,1⟩ plan0629 6 33 = true := by decide +kernel
theorem block0629_5_17 : evaluate ⟨6,9,1⟩ ⟨4,4,1⟩ plan0629 5 17 = true := by decide +kernel
theorem block0629_7_72 : evaluate ⟨6,9,1⟩ ⟨4,4,1⟩ plan0629 7 72 = true := by decide +kernel

end Diffraction.Enumeration.Checks
