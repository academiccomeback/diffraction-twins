import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (7, 7, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0302_4_0 : evaluate ⟨7,7,1⟩ ⟨3,2,1⟩ plan0302 4 0 = true := by decide +kernel
theorem block0302_4_1 : evaluate ⟨7,7,1⟩ ⟨3,2,1⟩ plan0302 4 1 = true := by decide +kernel
theorem block0302_4_2 : evaluate ⟨7,7,1⟩ ⟨3,2,1⟩ plan0302 4 2 = true := by decide +kernel
theorem block0302_5_6 : evaluate ⟨7,7,1⟩ ⟨3,2,1⟩ plan0302 5 6 = true := by decide +kernel
theorem block0302_5_7 : evaluate ⟨7,7,1⟩ ⟨3,2,1⟩ plan0302 5 7 = true := by decide +kernel
theorem block0302_4_4 : evaluate ⟨7,7,1⟩ ⟨3,2,1⟩ plan0302 4 4 = true := by decide +kernel
theorem block0302_4_5 : evaluate ⟨7,7,1⟩ ⟨3,2,1⟩ plan0302 4 5 = true := by decide +kernel
theorem block0302_5_12 : evaluate ⟨7,7,1⟩ ⟨3,2,1⟩ plan0302 5 12 = true := by decide +kernel
theorem block0302_5_13 : evaluate ⟨7,7,1⟩ ⟨3,2,1⟩ plan0302 5 13 = true := by decide +kernel
theorem block0302_4_7 : evaluate ⟨7,7,1⟩ ⟨3,2,1⟩ plan0302 4 7 = true := by decide +kernel
theorem block0302_4_8 : evaluate ⟨7,7,1⟩ ⟨3,2,1⟩ plan0302 4 8 = true := by decide +kernel
theorem block0302_5_18 : evaluate ⟨7,7,1⟩ ⟨3,2,1⟩ plan0302 5 18 = true := by decide +kernel
theorem block0302_5_19 : evaluate ⟨7,7,1⟩ ⟨3,2,1⟩ plan0302 5 19 = true := by decide +kernel
theorem block0302_4_10 : evaluate ⟨7,7,1⟩ ⟨3,2,1⟩ plan0302 4 10 = true := by decide +kernel
theorem block0302_4_11 : evaluate ⟨7,7,1⟩ ⟨3,2,1⟩ plan0302 4 11 = true := by decide +kernel
theorem block0302_4_12 : evaluate ⟨7,7,1⟩ ⟨3,2,1⟩ plan0302 4 12 = true := by decide +kernel
theorem block0302_4_13 : evaluate ⟨7,7,1⟩ ⟨3,2,1⟩ plan0302 4 13 = true := by decide +kernel
theorem block0302_4_14 : evaluate ⟨7,7,1⟩ ⟨3,2,1⟩ plan0302 4 14 = true := by decide +kernel
theorem block0302_4_15 : evaluate ⟨7,7,1⟩ ⟨3,2,1⟩ plan0302 4 15 = true := by decide +kernel
theorem block0303_0_0 : evaluate ⟨7,7,1⟩ ⟨6,6,1⟩ plan0303 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
