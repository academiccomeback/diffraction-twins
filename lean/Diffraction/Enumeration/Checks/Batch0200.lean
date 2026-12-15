import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (8, 4, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0279_2_3 : evaluate ⟨8,4,2⟩ ⟨5,1,1⟩ plan0279 2 3 = true := by decide +kernel
theorem block0505_0_0 : evaluate ⟨8,4,2⟩ ⟨5,3,2⟩ plan0505 0 0 = true := by decide +kernel
theorem block0525_4_0 : evaluate ⟨8,4,2⟩ ⟨5,2,1⟩ plan0525 4 0 = true := by decide +kernel
theorem block0525_4_1 : evaluate ⟨8,4,2⟩ ⟨5,2,1⟩ plan0525 4 1 = true := by decide +kernel
theorem block0525_4_2 : evaluate ⟨8,4,2⟩ ⟨5,2,1⟩ plan0525 4 2 = true := by decide +kernel
theorem block0525_4_3 : evaluate ⟨8,4,2⟩ ⟨5,2,1⟩ plan0525 4 3 = true := by decide +kernel
theorem block0525_4_4 : evaluate ⟨8,4,2⟩ ⟨5,2,1⟩ plan0525 4 4 = true := by decide +kernel
theorem block0525_4_5 : evaluate ⟨8,4,2⟩ ⟨5,2,1⟩ plan0525 4 5 = true := by decide +kernel
theorem block0525_4_6 : evaluate ⟨8,4,2⟩ ⟨5,2,1⟩ plan0525 4 6 = true := by decide +kernel
theorem block0525_4_7 : evaluate ⟨8,4,2⟩ ⟨5,2,1⟩ plan0525 4 7 = true := by decide +kernel
theorem block0525_5_16 : evaluate ⟨8,4,2⟩ ⟨5,2,1⟩ plan0525 5 16 = true := by decide +kernel
theorem block0525_6_34 : evaluate ⟨8,4,2⟩ ⟨5,2,1⟩ plan0525 6 34 = true := by decide +kernel
theorem block0525_6_35 : evaluate ⟨8,4,2⟩ ⟨5,2,1⟩ plan0525 6 35 = true := by decide +kernel
theorem block0525_5_18 : evaluate ⟨8,4,2⟩ ⟨5,2,1⟩ plan0525 5 18 = true := by decide +kernel
theorem block0525_6_38 : evaluate ⟨8,4,2⟩ ⟨5,2,1⟩ plan0525 6 38 = true := by decide +kernel
theorem block0525_6_39 : evaluate ⟨8,4,2⟩ ⟨5,2,1⟩ plan0525 6 39 = true := by decide +kernel
theorem block0525_5_20 : evaluate ⟨8,4,2⟩ ⟨5,2,1⟩ plan0525 5 20 = true := by decide +kernel
theorem block0525_6_42 : evaluate ⟨8,4,2⟩ ⟨5,2,1⟩ plan0525 6 42 = true := by decide +kernel
theorem block0525_6_43 : evaluate ⟨8,4,2⟩ ⟨5,2,1⟩ plan0525 6 43 = true := by decide +kernel
theorem block0525_5_22 : evaluate ⟨8,4,2⟩ ⟨5,2,1⟩ plan0525 5 22 = true := by decide +kernel
theorem block0525_6_46 : evaluate ⟨8,4,2⟩ ⟨5,2,1⟩ plan0525 6 46 = true := by decide +kernel
theorem block0525_6_47 : evaluate ⟨8,4,2⟩ ⟨5,2,1⟩ plan0525 6 47 = true := by decide +kernel
theorem block0525_5_24 : evaluate ⟨8,4,2⟩ ⟨5,2,1⟩ plan0525 5 24 = true := by decide +kernel

end Diffraction.Enumeration.Checks
