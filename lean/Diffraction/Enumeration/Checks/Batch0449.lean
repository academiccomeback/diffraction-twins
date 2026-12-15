import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (6, 6, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0679_2_0 : evaluate ⟨6,6,2⟩ ⟨4,3,2⟩ plan0679 2 0 = true := by decide +kernel
theorem block0679_3_2 : evaluate ⟨6,6,2⟩ ⟨4,3,2⟩ plan0679 3 2 = true := by decide +kernel
theorem block0679_3_3 : evaluate ⟨6,6,2⟩ ⟨4,3,2⟩ plan0679 3 3 = true := by decide +kernel
theorem block0679_4_8 : evaluate ⟨6,6,2⟩ ⟨4,3,2⟩ plan0679 4 8 = true := by decide +kernel
theorem block0679_4_9 : evaluate ⟨6,6,2⟩ ⟨4,3,2⟩ plan0679 4 9 = true := by decide +kernel
theorem block0679_4_10 : evaluate ⟨6,6,2⟩ ⟨4,3,2⟩ plan0679 4 10 = true := by decide +kernel
theorem block0679_4_11 : evaluate ⟨6,6,2⟩ ⟨4,3,2⟩ plan0679 4 11 = true := by decide +kernel
theorem block0679_4_12 : evaluate ⟨6,6,2⟩ ⟨4,3,2⟩ plan0679 4 12 = true := by decide +kernel
theorem block0679_4_13 : evaluate ⟨6,6,2⟩ ⟨4,3,2⟩ plan0679 4 13 = true := by decide +kernel
theorem block0679_4_14 : evaluate ⟨6,6,2⟩ ⟨4,3,2⟩ plan0679 4 14 = true := by decide +kernel
theorem block0679_4_15 : evaluate ⟨6,6,2⟩ ⟨4,3,2⟩ plan0679 4 15 = true := by decide +kernel
theorem block0696_6_0 : evaluate ⟨6,6,2⟩ ⟨4,4,1⟩ plan0696 6 0 = true := by decide +kernel
theorem block0696_6_1 : evaluate ⟨6,6,2⟩ ⟨4,4,1⟩ plan0696 6 1 = true := by decide +kernel
theorem block0696_6_2 : evaluate ⟨6,6,2⟩ ⟨4,4,1⟩ plan0696 6 2 = true := by decide +kernel
theorem block0696_6_3 : evaluate ⟨6,6,2⟩ ⟨4,4,1⟩ plan0696 6 3 = true := by decide +kernel
theorem block0696_6_4 : evaluate ⟨6,6,2⟩ ⟨4,4,1⟩ plan0696 6 4 = true := by decide +kernel
theorem block0696_6_5 : evaluate ⟨6,6,2⟩ ⟨4,4,1⟩ plan0696 6 5 = true := by decide +kernel
theorem block0696_6_6 : evaluate ⟨6,6,2⟩ ⟨4,4,1⟩ plan0696 6 6 = true := by decide +kernel
theorem block0696_6_7 : evaluate ⟨6,6,2⟩ ⟨4,4,1⟩ plan0696 6 7 = true := by decide +kernel
theorem block0696_6_8 : evaluate ⟨6,6,2⟩ ⟨4,4,1⟩ plan0696 6 8 = true := by decide +kernel

end Diffraction.Enumeration.Checks
