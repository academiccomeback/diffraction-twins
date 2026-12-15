import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (12, 3, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0799_4_14 : evaluate ⟨12,3,2⟩ ⟨8,1,2⟩ plan0799 4 14 = true := by decide +kernel
theorem block0799_4_15 : evaluate ⟨12,3,2⟩ ⟨8,1,2⟩ plan0799 4 15 = true := by decide +kernel
theorem block0902_4_0 : evaluate ⟨12,3,2⟩ ⟨3,2,2⟩ plan0902 4 0 = true := by decide +kernel
theorem block0902_4_1 : evaluate ⟨12,3,2⟩ ⟨3,2,2⟩ plan0902 4 1 = true := by decide +kernel
theorem block0902_4_2 : evaluate ⟨12,3,2⟩ ⟨3,2,2⟩ plan0902 4 2 = true := by decide +kernel
theorem block0902_4_3 : evaluate ⟨12,3,2⟩ ⟨3,2,2⟩ plan0902 4 3 = true := by decide +kernel
theorem block0902_4_4 : evaluate ⟨12,3,2⟩ ⟨3,2,2⟩ plan0902 4 4 = true := by decide +kernel
theorem block0902_4_5 : evaluate ⟨12,3,2⟩ ⟨3,2,2⟩ plan0902 4 5 = true := by decide +kernel
theorem block0902_4_6 : evaluate ⟨12,3,2⟩ ⟨3,2,2⟩ plan0902 4 6 = true := by decide +kernel
theorem block0902_4_7 : evaluate ⟨12,3,2⟩ ⟨3,2,2⟩ plan0902 4 7 = true := by decide +kernel
theorem block0902_5_16 : evaluate ⟨12,3,2⟩ ⟨3,2,2⟩ plan0902 5 16 = true := by decide +kernel
theorem block0902_5_17 : evaluate ⟨12,3,2⟩ ⟨3,2,2⟩ plan0902 5 17 = true := by decide +kernel
theorem block0902_5_18 : evaluate ⟨12,3,2⟩ ⟨3,2,2⟩ plan0902 5 18 = true := by decide +kernel
theorem block0902_5_19 : evaluate ⟨12,3,2⟩ ⟨3,2,2⟩ plan0902 5 19 = true := by decide +kernel
theorem block0902_5_20 : evaluate ⟨12,3,2⟩ ⟨3,2,2⟩ plan0902 5 20 = true := by decide +kernel
theorem block0902_5_21 : evaluate ⟨12,3,2⟩ ⟨3,2,2⟩ plan0902 5 21 = true := by decide +kernel
theorem block0902_5_22 : evaluate ⟨12,3,2⟩ ⟨3,2,2⟩ plan0902 5 22 = true := by decide +kernel

end Diffraction.Enumeration.Checks
