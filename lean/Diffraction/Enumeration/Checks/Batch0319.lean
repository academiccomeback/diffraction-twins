import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (4, 9, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0123_0_0 : evaluate ⟨4,9,2⟩ ⟨4,6,2⟩ plan0123 0 0 = true := by decide +kernel
theorem block0207_0_0 : evaluate ⟨4,9,2⟩ ⟨3,8,2⟩ plan0207 0 0 = true := by decide +kernel
theorem block0250_1_0 : evaluate ⟨4,9,2⟩ ⟨3,2,1⟩ plan0250 1 0 = true := by decide +kernel
theorem block0250_1_1 : evaluate ⟨4,9,2⟩ ⟨3,2,1⟩ plan0250 1 1 = true := by decide +kernel
theorem block0295_0_0 : evaluate ⟨4,9,2⟩ ⟨4,5,2⟩ plan0295 0 0 = true := by decide +kernel
theorem block0330_1_0 : evaluate ⟨4,9,2⟩ ⟨3,7,2⟩ plan0330 1 0 = true := by decide +kernel
theorem block0330_2_2 : evaluate ⟨4,9,2⟩ ⟨3,7,2⟩ plan0330 2 2 = true := by decide +kernel
theorem block0330_2_3 : evaluate ⟨4,9,2⟩ ⟨3,7,2⟩ plan0330 2 3 = true := by decide +kernel
theorem block0363_2_0 : evaluate ⟨4,9,2⟩ ⟨3,3,1⟩ plan0363 2 0 = true := by decide +kernel
theorem block0363_2_1 : evaluate ⟨4,9,2⟩ ⟨3,3,1⟩ plan0363 2 1 = true := by decide +kernel
theorem block0363_1_1 : evaluate ⟨4,9,2⟩ ⟨3,3,1⟩ plan0363 1 1 = true := by decide +kernel
theorem block0492_2_0 : evaluate ⟨4,9,2⟩ ⟨3,6,2⟩ plan0492 2 0 = true := by decide +kernel
theorem block0492_3_2 : evaluate ⟨4,9,2⟩ ⟨3,6,2⟩ plan0492 3 2 = true := by decide +kernel
theorem block0492_3_3 : evaluate ⟨4,9,2⟩ ⟨3,6,2⟩ plan0492 3 3 = true := by decide +kernel
theorem block0492_3_4 : evaluate ⟨4,9,2⟩ ⟨3,6,2⟩ plan0492 3 4 = true := by decide +kernel
theorem block0492_3_5 : evaluate ⟨4,9,2⟩ ⟨3,6,2⟩ plan0492 3 5 = true := by decide +kernel
theorem block0492_2_3 : evaluate ⟨4,9,2⟩ ⟨3,6,2⟩ plan0492 2 3 = true := by decide +kernel
theorem block0521_5_0 : evaluate ⟨4,9,2⟩ ⟨3,4,1⟩ plan0521 5 0 = true := by decide +kernel
theorem block0521_5_1 : evaluate ⟨4,9,2⟩ ⟨3,4,1⟩ plan0521 5 1 = true := by decide +kernel
theorem block0521_4_1 : evaluate ⟨4,9,2⟩ ⟨3,4,1⟩ plan0521 4 1 = true := by decide +kernel
theorem block0521_4_2 : evaluate ⟨4,9,2⟩ ⟨3,4,1⟩ plan0521 4 2 = true := by decide +kernel
theorem block0521_4_3 : evaluate ⟨4,9,2⟩ ⟨3,4,1⟩ plan0521 4 3 = true := by decide +kernel
theorem block0521_4_4 : evaluate ⟨4,9,2⟩ ⟨3,4,1⟩ plan0521 4 4 = true := by decide +kernel
theorem block0521_4_5 : evaluate ⟨4,9,2⟩ ⟨3,4,1⟩ plan0521 4 5 = true := by decide +kernel
theorem block0521_4_6 : evaluate ⟨4,9,2⟩ ⟨3,4,1⟩ plan0521 4 6 = true := by decide +kernel
theorem block0521_4_7 : evaluate ⟨4,9,2⟩ ⟨3,4,1⟩ plan0521 4 7 = true := by decide +kernel

end Diffraction.Enumeration.Checks
