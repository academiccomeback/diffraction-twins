import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (9, 6, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0412_2_1 : evaluate ⟨9,6,1⟩ ⟨6,5,1⟩ plan0412 2 1 = true := by decide +kernel
theorem block0412_3_4 : evaluate ⟨9,6,1⟩ ⟨6,5,1⟩ plan0412 3 4 = true := by decide +kernel
theorem block0412_3_5 : evaluate ⟨9,6,1⟩ ⟨6,5,1⟩ plan0412 3 5 = true := by decide +kernel
theorem block0412_4_12 : evaluate ⟨9,6,1⟩ ⟨6,5,1⟩ plan0412 4 12 = true := by decide +kernel
theorem block0412_4_13 : evaluate ⟨9,6,1⟩ ⟨6,5,1⟩ plan0412 4 13 = true := by decide +kernel
theorem block0412_3_7 : evaluate ⟨9,6,1⟩ ⟨6,5,1⟩ plan0412 3 7 = true := by decide +kernel
theorem block0413_2_0 : evaluate ⟨9,6,1⟩ ⟨7,4,1⟩ plan0413 2 0 = true := by decide +kernel
theorem block0413_2_1 : evaluate ⟨9,6,1⟩ ⟨7,4,1⟩ plan0413 2 1 = true := by decide +kernel
theorem block0413_2_2 : evaluate ⟨9,6,1⟩ ⟨7,4,1⟩ plan0413 2 2 = true := by decide +kernel
theorem block0413_2_3 : evaluate ⟨9,6,1⟩ ⟨7,4,1⟩ plan0413 2 3 = true := by decide +kernel
theorem block0469_4_0 : evaluate ⟨9,6,1⟩ ⟨5,3,1⟩ plan0469 4 0 = true := by decide +kernel
theorem block0469_4_1 : evaluate ⟨9,6,1⟩ ⟨5,3,1⟩ plan0469 4 1 = true := by decide +kernel
theorem block0469_4_2 : evaluate ⟨9,6,1⟩ ⟨5,3,1⟩ plan0469 4 2 = true := by decide +kernel
theorem block0469_5_6 : evaluate ⟨9,6,1⟩ ⟨5,3,1⟩ plan0469 5 6 = true := by decide +kernel
theorem block0469_5_7 : evaluate ⟨9,6,1⟩ ⟨5,3,1⟩ plan0469 5 7 = true := by decide +kernel
theorem block0469_4_4 : evaluate ⟨9,6,1⟩ ⟨5,3,1⟩ plan0469 4 4 = true := by decide +kernel
theorem block0469_5_10 : evaluate ⟨9,6,1⟩ ⟨5,3,1⟩ plan0469 5 10 = true := by decide +kernel
theorem block0469_5_11 : evaluate ⟨9,6,1⟩ ⟨5,3,1⟩ plan0469 5 11 = true := by decide +kernel
theorem block0469_5_12 : evaluate ⟨9,6,1⟩ ⟨5,3,1⟩ plan0469 5 12 = true := by decide +kernel
theorem block0469_6_26 : evaluate ⟨9,6,1⟩ ⟨5,3,1⟩ plan0469 6 26 = true := by decide +kernel
theorem block0469_6_27 : evaluate ⟨9,6,1⟩ ⟨5,3,1⟩ plan0469 6 27 = true := by decide +kernel
theorem block0469_5_14 : evaluate ⟨9,6,1⟩ ⟨5,3,1⟩ plan0469 5 14 = true := by decide +kernel
theorem block0469_6_30 : evaluate ⟨9,6,1⟩ ⟨5,3,1⟩ plan0469 6 30 = true := by decide +kernel

end Diffraction.Enumeration.Checks
