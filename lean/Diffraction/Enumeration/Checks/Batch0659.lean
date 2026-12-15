import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (18, 2, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0220_4_2 : evaluate ⟨18,2,2⟩ ⟨8,2,1⟩ plan0220 4 2 = true := by decide +kernel
theorem block0220_4_3 : evaluate ⟨18,2,2⟩ ⟨8,2,1⟩ plan0220 4 3 = true := by decide +kernel
theorem block0220_4_4 : evaluate ⟨18,2,2⟩ ⟨8,2,1⟩ plan0220 4 4 = true := by decide +kernel
theorem block0220_4_5 : evaluate ⟨18,2,2⟩ ⟨8,2,1⟩ plan0220 4 5 = true := by decide +kernel
theorem block0220_4_6 : evaluate ⟨18,2,2⟩ ⟨8,2,1⟩ plan0220 4 6 = true := by decide +kernel
theorem block0220_4_7 : evaluate ⟨18,2,2⟩ ⟨8,2,1⟩ plan0220 4 7 = true := by decide +kernel
theorem block0220_6_32 : evaluate ⟨18,2,2⟩ ⟨8,2,1⟩ plan0220 6 32 = true := by decide +kernel
theorem block0220_6_33 : evaluate ⟨18,2,2⟩ ⟨8,2,1⟩ plan0220 6 33 = true := by decide +kernel
theorem block0220_5_17 : evaluate ⟨18,2,2⟩ ⟨8,2,1⟩ plan0220 5 17 = true := by decide +kernel
theorem block0220_5_18 : evaluate ⟨18,2,2⟩ ⟨8,2,1⟩ plan0220 5 18 = true := by decide +kernel
theorem block0220_5_19 : evaluate ⟨18,2,2⟩ ⟨8,2,1⟩ plan0220 5 19 = true := by decide +kernel
theorem block0220_5_20 : evaluate ⟨18,2,2⟩ ⟨8,2,1⟩ plan0220 5 20 = true := by decide +kernel
theorem block0220_5_21 : evaluate ⟨18,2,2⟩ ⟨8,2,1⟩ plan0220 5 21 = true := by decide +kernel
theorem block0220_5_22 : evaluate ⟨18,2,2⟩ ⟨8,2,1⟩ plan0220 5 22 = true := by decide +kernel
theorem block0220_5_23 : evaluate ⟨18,2,2⟩ ⟨8,2,1⟩ plan0220 5 23 = true := by decide +kernel
theorem block0220_5_24 : evaluate ⟨18,2,2⟩ ⟨8,2,1⟩ plan0220 5 24 = true := by decide +kernel
theorem block0220_5_25 : evaluate ⟨18,2,2⟩ ⟨8,2,1⟩ plan0220 5 25 = true := by decide +kernel
theorem block0220_5_26 : evaluate ⟨18,2,2⟩ ⟨8,2,1⟩ plan0220 5 26 = true := by decide +kernel

end Diffraction.Enumeration.Checks
