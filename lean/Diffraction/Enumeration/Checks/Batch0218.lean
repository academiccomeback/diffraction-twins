import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (11, 3, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0512_5_31 : evaluate ⟨11,3,2⟩ ⟨7,2,1⟩ plan0512 5 31 = true := by decide +kernel
theorem block0596_0_0 : evaluate ⟨11,3,2⟩ ⟨10,3,1⟩ plan0596 0 0 = true := by decide +kernel
theorem block0603_0_0 : evaluate ⟨11,3,2⟩ ⟨3,1,2⟩ plan0603 0 0 = true := by decide +kernel
theorem block0607_0_0 : evaluate ⟨11,3,2⟩ ⟨5,3,2⟩ plan0607 0 0 = true := by decide +kernel
theorem block0609_1_0 : evaluate ⟨11,3,2⟩ ⟨8,1,1⟩ plan0609 1 0 = true := by decide +kernel
theorem block0609_2_2 : evaluate ⟨11,3,2⟩ ⟨8,1,1⟩ plan0609 2 2 = true := by decide +kernel
theorem block0609_2_3 : evaluate ⟨11,3,2⟩ ⟨8,1,1⟩ plan0609 2 3 = true := by decide +kernel
theorem block0683_1_0 : evaluate ⟨11,3,2⟩ ⟨5,2,2⟩ plan0683 1 0 = true := by decide +kernel
theorem block0683_3_4 : evaluate ⟨11,3,2⟩ ⟨5,2,2⟩ plan0683 3 4 = true := by decide +kernel
theorem block0683_3_5 : evaluate ⟨11,3,2⟩ ⟨5,2,2⟩ plan0683 3 5 = true := by decide +kernel
theorem block0683_3_6 : evaluate ⟨11,3,2⟩ ⟨5,2,2⟩ plan0683 3 6 = true := by decide +kernel
theorem block0683_3_7 : evaluate ⟨11,3,2⟩ ⟨5,2,2⟩ plan0683 3 7 = true := by decide +kernel
theorem block0690_4_0 : evaluate ⟨11,3,2⟩ ⟨8,2,1⟩ plan0690 4 0 = true := by decide +kernel
theorem block0690_4_1 : evaluate ⟨11,3,2⟩ ⟨8,2,1⟩ plan0690 4 1 = true := by decide +kernel
theorem block0690_4_2 : evaluate ⟨11,3,2⟩ ⟨8,2,1⟩ plan0690 4 2 = true := by decide +kernel
theorem block0690_4_3 : evaluate ⟨11,3,2⟩ ⟨8,2,1⟩ plan0690 4 3 = true := by decide +kernel
theorem block0690_4_4 : evaluate ⟨11,3,2⟩ ⟨8,2,1⟩ plan0690 4 4 = true := by decide +kernel
theorem block0690_4_5 : evaluate ⟨11,3,2⟩ ⟨8,2,1⟩ plan0690 4 5 = true := by decide +kernel
theorem block0690_4_6 : evaluate ⟨11,3,2⟩ ⟨8,2,1⟩ plan0690 4 6 = true := by decide +kernel
theorem block0690_4_7 : evaluate ⟨11,3,2⟩ ⟨8,2,1⟩ plan0690 4 7 = true := by decide +kernel
theorem block0690_5_16 : evaluate ⟨11,3,2⟩ ⟨8,2,1⟩ plan0690 5 16 = true := by decide +kernel
theorem block0690_5_17 : evaluate ⟨11,3,2⟩ ⟨8,2,1⟩ plan0690 5 17 = true := by decide +kernel
theorem block0690_5_18 : evaluate ⟨11,3,2⟩ ⟨8,2,1⟩ plan0690 5 18 = true := by decide +kernel
theorem block0690_5_19 : evaluate ⟨11,3,2⟩ ⟨8,2,1⟩ plan0690 5 19 = true := by decide +kernel
theorem block0690_5_20 : evaluate ⟨11,3,2⟩ ⟨8,2,1⟩ plan0690 5 20 = true := by decide +kernel

end Diffraction.Enumeration.Checks
