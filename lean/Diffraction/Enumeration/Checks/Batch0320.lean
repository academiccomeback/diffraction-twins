import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (4, 9, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0521_3_4 : evaluate ⟨4,9,2⟩ ⟨3,4,1⟩ plan0521 3 4 = true := by decide +kernel
theorem block0521_3_5 : evaluate ⟨4,9,2⟩ ⟨3,4,1⟩ plan0521 3 5 = true := by decide +kernel
theorem block0521_2_3 : evaluate ⟨4,9,2⟩ ⟨3,4,1⟩ plan0521 2 3 = true := by decide +kernel
theorem block0676_1_0 : evaluate ⟨4,9,2⟩ ⟨3,5,2⟩ plan0676 1 0 = true := by decide +kernel
theorem block0676_2_2 : evaluate ⟨4,9,2⟩ ⟨3,5,2⟩ plan0676 2 2 = true := by decide +kernel
theorem block0676_2_3 : evaluate ⟨4,9,2⟩ ⟨3,5,2⟩ plan0676 2 3 = true := by decide +kernel
theorem block0704_4_0 : evaluate ⟨4,9,2⟩ ⟨3,5,1⟩ plan0704 4 0 = true := by decide +kernel
theorem block0704_4_1 : evaluate ⟨4,9,2⟩ ⟨3,5,1⟩ plan0704 4 1 = true := by decide +kernel
theorem block0704_3_1 : evaluate ⟨4,9,2⟩ ⟨3,5,1⟩ plan0704 3 1 = true := by decide +kernel
theorem block0704_4_4 : evaluate ⟨4,9,2⟩ ⟨3,5,1⟩ plan0704 4 4 = true := by decide +kernel
theorem block0704_4_5 : evaluate ⟨4,9,2⟩ ⟨3,5,1⟩ plan0704 4 5 = true := by decide +kernel
theorem block0704_3_3 : evaluate ⟨4,9,2⟩ ⟨3,5,1⟩ plan0704 3 3 = true := by decide +kernel
theorem block0704_2_2 : evaluate ⟨4,9,2⟩ ⟨3,5,1⟩ plan0704 2 2 = true := by decide +kernel
theorem block0704_2_3 : evaluate ⟨4,9,2⟩ ⟨3,5,1⟩ plan0704 2 3 = true := by decide +kernel
theorem block0766_0_0 : evaluate ⟨4,9,2⟩ ⟨4,4,2⟩ plan0766 0 0 = true := by decide +kernel
theorem block0904_2_0 : evaluate ⟨4,9,2⟩ ⟨3,4,2⟩ plan0904 2 0 = true := by decide +kernel
theorem block0904_3_2 : evaluate ⟨4,9,2⟩ ⟨3,4,2⟩ plan0904 3 2 = true := by decide +kernel
theorem block0904_3_3 : evaluate ⟨4,9,2⟩ ⟨3,4,2⟩ plan0904 3 3 = true := by decide +kernel
theorem block0904_3_4 : evaluate ⟨4,9,2⟩ ⟨3,4,2⟩ plan0904 3 4 = true := by decide +kernel
theorem block0904_3_5 : evaluate ⟨4,9,2⟩ ⟨3,4,2⟩ plan0904 3 5 = true := by decide +kernel
theorem block0904_3_6 : evaluate ⟨4,9,2⟩ ⟨3,4,2⟩ plan0904 3 6 = true := by decide +kernel
theorem block0904_3_7 : evaluate ⟨4,9,2⟩ ⟨3,4,2⟩ plan0904 3 7 = true := by decide +kernel
theorem block0927_3_0 : evaluate ⟨4,9,2⟩ ⟨3,6,1⟩ plan0927 3 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
