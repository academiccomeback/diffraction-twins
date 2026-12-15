import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (16, 2, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0507_4_15 : evaluate ⟨16,2,2⟩ ⟨8,2,1⟩ plan0507 4 15 = true := by decide +kernel
theorem block0508_0_0 : evaluate ⟨16,2,2⟩ ⟨11,1,2⟩ plan0508 0 0 = true := by decide +kernel
theorem block0509_0_0 : evaluate ⟨16,2,2⟩ ⟨11,2,1⟩ plan0509 0 0 = true := by decide +kernel
theorem block0513_1_0 : evaluate ⟨16,2,2⟩ ⟨7,1,2⟩ plan0513 1 0 = true := by decide +kernel
theorem block0513_3_4 : evaluate ⟨16,2,2⟩ ⟨7,1,2⟩ plan0513 3 4 = true := by decide +kernel
theorem block0513_3_5 : evaluate ⟨16,2,2⟩ ⟨7,1,2⟩ plan0513 3 5 = true := by decide +kernel
theorem block0513_3_6 : evaluate ⟨16,2,2⟩ ⟨7,1,2⟩ plan0513 3 6 = true := by decide +kernel
theorem block0513_3_7 : evaluate ⟨16,2,2⟩ ⟨7,1,2⟩ plan0513 3 7 = true := by decide +kernel
theorem block0514_1_0 : evaluate ⟨16,2,2⟩ ⟨7,2,1⟩ plan0514 1 0 = true := by decide +kernel
theorem block0514_3_4 : evaluate ⟨16,2,2⟩ ⟨7,2,1⟩ plan0514 3 4 = true := by decide +kernel
theorem block0514_3_5 : evaluate ⟨16,2,2⟩ ⟨7,2,1⟩ plan0514 3 5 = true := by decide +kernel
theorem block0514_3_6 : evaluate ⟨16,2,2⟩ ⟨7,2,1⟩ plan0514 3 6 = true := by decide +kernel
theorem block0514_3_7 : evaluate ⟨16,2,2⟩ ⟨7,2,1⟩ plan0514 3 7 = true := by decide +kernel
theorem block0515_0_0 : evaluate ⟨16,2,2⟩ ⟨12,1,2⟩ plan0515 0 0 = true := by decide +kernel
theorem block0516_0_0 : evaluate ⟨16,2,2⟩ ⟨12,2,1⟩ plan0516 0 0 = true := by decide +kernel
theorem block0517_1_0 : evaluate ⟨16,2,2⟩ ⟨6,1,2⟩ plan0517 1 0 = true := by decide +kernel
theorem block0517_1_1 : evaluate ⟨16,2,2⟩ ⟨6,1,2⟩ plan0517 1 1 = true := by decide +kernel
theorem block0518_1_0 : evaluate ⟨16,2,2⟩ ⟨6,2,1⟩ plan0518 1 0 = true := by decide +kernel
theorem block0518_1_1 : evaluate ⟨16,2,2⟩ ⟨6,2,1⟩ plan0518 1 1 = true := by decide +kernel
theorem block0519_0_0 : evaluate ⟨16,2,2⟩ ⟨13,1,2⟩ plan0519 0 0 = true := by decide +kernel
theorem block0520_0_0 : evaluate ⟨16,2,2⟩ ⟨13,2,1⟩ plan0520 0 0 = true := by decide +kernel
theorem block0528_0_0 : evaluate ⟨16,2,2⟩ ⟨5,1,2⟩ plan0528 0 0 = true := by decide +kernel
theorem block0529_0_0 : evaluate ⟨16,2,2⟩ ⟨5,2,1⟩ plan0529 0 0 = true := by decide +kernel
theorem block0530_0_0 : evaluate ⟨16,2,2⟩ ⟨14,1,2⟩ plan0530 0 0 = true := by decide +kernel
theorem block0531_0_0 : evaluate ⟨16,2,2⟩ ⟨14,2,1⟩ plan0531 0 0 = true := by decide +kernel
theorem block0532_0_0 : evaluate ⟨16,2,2⟩ ⟨4,1,2⟩ plan0532 0 0 = true := by decide +kernel
theorem block0533_0_0 : evaluate ⟨16,2,2⟩ ⟨4,2,1⟩ plan0533 0 0 = true := by decide +kernel
theorem block0534_0_0 : evaluate ⟨16,2,2⟩ ⟨15,1,2⟩ plan0534 0 0 = true := by decide +kernel
theorem block0535_0_0 : evaluate ⟨16,2,2⟩ ⟨15,2,1⟩ plan0535 0 0 = true := by decide +kernel
theorem block0541_0_0 : evaluate ⟨16,2,2⟩ ⟨3,1,2⟩ plan0541 0 0 = true := by decide +kernel
theorem block0542_0_0 : evaluate ⟨16,2,2⟩ ⟨3,2,1⟩ plan0542 0 0 = true := by decide +kernel
theorem block0590_0_0 : evaluate ⟨16,2,2⟩ ⟨6,2,2⟩ plan0590 0 0 = true := by decide +kernel
theorem block0594_1_0 : evaluate ⟨16,2,2⟩ ⟨12,1,1⟩ plan0594 1 0 = true := by decide +kernel
theorem block0594_2_2 : evaluate ⟨16,2,2⟩ ⟨12,1,1⟩ plan0594 2 2 = true := by decide +kernel

end Diffraction.Enumeration.Checks
