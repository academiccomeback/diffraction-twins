import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (9, 4, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0699_6_59 : evaluate ⟨9,4,2⟩ ⟨7,2,1⟩ plan0699 6 59 = true := by decide +kernel
theorem block0699_6_60 : evaluate ⟨9,4,2⟩ ⟨7,2,1⟩ plan0699 6 60 = true := by decide +kernel
theorem block0699_6_61 : evaluate ⟨9,4,2⟩ ⟨7,2,1⟩ plan0699 6 61 = true := by decide +kernel
theorem block0699_6_62 : evaluate ⟨9,4,2⟩ ⟨7,2,1⟩ plan0699 6 62 = true := by decide +kernel
theorem block0699_7_126 : evaluate ⟨9,4,2⟩ ⟨7,2,1⟩ plan0699 7 126 = true := by decide +kernel
theorem block0699_7_127 : evaluate ⟨9,4,2⟩ ⟨7,2,1⟩ plan0699 7 127 = true := by decide +kernel
theorem block0755_0_0 : evaluate ⟨9,4,2⟩ ⟨7,4,1⟩ plan0755 0 0 = true := by decide +kernel
theorem block0760_1_0 : evaluate ⟨9,4,2⟩ ⟨4,1,2⟩ plan0760 1 0 = true := by decide +kernel
theorem block0760_1_1 : evaluate ⟨9,4,2⟩ ⟨4,1,2⟩ plan0760 1 1 = true := by decide +kernel
theorem block0768_0_0 : evaluate ⟨9,4,2⟩ ⟨4,4,2⟩ plan0768 0 0 = true := by decide +kernel
theorem block0771_1_0 : evaluate ⟨9,4,2⟩ ⟨7,1,1⟩ plan0771 1 0 = true := by decide +kernel
theorem block0771_2_2 : evaluate ⟨9,4,2⟩ ⟨7,1,1⟩ plan0771 2 2 = true := by decide +kernel
theorem block0771_2_3 : evaluate ⟨9,4,2⟩ ⟨7,1,1⟩ plan0771 2 3 = true := by decide +kernel
theorem block0792_6_0 : evaluate ⟨9,4,2⟩ ⟨3,2,2⟩ plan0792 6 0 = true := by decide +kernel
theorem block0792_6_1 : evaluate ⟨9,4,2⟩ ⟨3,2,2⟩ plan0792 6 1 = true := by decide +kernel
theorem block0792_6_2 : evaluate ⟨9,4,2⟩ ⟨3,2,2⟩ plan0792 6 2 = true := by decide +kernel
theorem block0792_6_3 : evaluate ⟨9,4,2⟩ ⟨3,2,2⟩ plan0792 6 3 = true := by decide +kernel
theorem block0792_6_4 : evaluate ⟨9,4,2⟩ ⟨3,2,2⟩ plan0792 6 4 = true := by decide +kernel
theorem block0792_6_5 : evaluate ⟨9,4,2⟩ ⟨3,2,2⟩ plan0792 6 5 = true := by decide +kernel
theorem block0792_6_6 : evaluate ⟨9,4,2⟩ ⟨3,2,2⟩ plan0792 6 6 = true := by decide +kernel
theorem block0792_6_7 : evaluate ⟨9,4,2⟩ ⟨3,2,2⟩ plan0792 6 7 = true := by decide +kernel

end Diffraction.Enumeration.Checks
