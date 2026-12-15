import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (5, 7, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0242_8_193 : evaluate ⟨5,7,2⟩ ⟨3,3,1⟩ plan0242 8 193 = true := by decide +kernel
theorem block0242_7_97 : evaluate ⟨5,7,2⟩ ⟨3,3,1⟩ plan0242 7 97 = true := by decide +kernel
theorem block0242_6_49 : evaluate ⟨5,7,2⟩ ⟨3,3,1⟩ plan0242 6 49 = true := by decide +kernel
theorem block0242_5_25 : evaluate ⟨5,7,2⟩ ⟨3,3,1⟩ plan0242 5 25 = true := by decide +kernel
theorem block0242_4_13 : evaluate ⟨5,7,2⟩ ⟨3,3,1⟩ plan0242 4 13 = true := by decide +kernel
theorem block0242_4_14 : evaluate ⟨5,7,2⟩ ⟨3,3,1⟩ plan0242 4 14 = true := by decide +kernel
theorem block0242_4_15 : evaluate ⟨5,7,2⟩ ⟨3,3,1⟩ plan0242 4 15 = true := by decide +kernel
theorem block0278_0_0 : evaluate ⟨5,7,2⟩ ⟨5,4,2⟩ plan0278 0 0 = true := by decide +kernel
theorem block0495_1_0 : evaluate ⟨5,7,2⟩ ⟨4,4,2⟩ plan0495 1 0 = true := by decide +kernel
theorem block0495_2_2 : evaluate ⟨5,7,2⟩ ⟨4,4,2⟩ plan0495 2 2 = true := by decide +kernel
theorem block0495_2_3 : evaluate ⟨5,7,2⟩ ⟨4,4,2⟩ plan0495 2 3 = true := by decide +kernel
theorem block0522_5_0 : evaluate ⟨5,7,2⟩ ⟨3,4,1⟩ plan0522 5 0 = true := by decide +kernel
theorem block0522_6_2 : evaluate ⟨5,7,2⟩ ⟨3,4,1⟩ plan0522 6 2 = true := by decide +kernel
theorem block0522_6_3 : evaluate ⟨5,7,2⟩ ⟨3,4,1⟩ plan0522 6 3 = true := by decide +kernel
theorem block0522_5_2 : evaluate ⟨5,7,2⟩ ⟨3,4,1⟩ plan0522 5 2 = true := by decide +kernel
theorem block0522_5_3 : evaluate ⟨5,7,2⟩ ⟨3,4,1⟩ plan0522 5 3 = true := by decide +kernel
theorem block0522_6_8 : evaluate ⟨5,7,2⟩ ⟨3,4,1⟩ plan0522 6 8 = true := by decide +kernel
theorem block0522_6_9 : evaluate ⟨5,7,2⟩ ⟨3,4,1⟩ plan0522 6 9 = true := by decide +kernel
theorem block0522_5_5 : evaluate ⟨5,7,2⟩ ⟨3,4,1⟩ plan0522 5 5 = true := by decide +kernel
theorem block0522_5_6 : evaluate ⟨5,7,2⟩ ⟨3,4,1⟩ plan0522 5 6 = true := by decide +kernel
theorem block0522_5_7 : evaluate ⟨5,7,2⟩ ⟨3,4,1⟩ plan0522 5 7 = true := by decide +kernel
theorem block0522_5_8 : evaluate ⟨5,7,2⟩ ⟨3,4,1⟩ plan0522 5 8 = true := by decide +kernel
theorem block0522_6_18 : evaluate ⟨5,7,2⟩ ⟨3,4,1⟩ plan0522 6 18 = true := by decide +kernel
theorem block0522_6_19 : evaluate ⟨5,7,2⟩ ⟨3,4,1⟩ plan0522 6 19 = true := by decide +kernel

end Diffraction.Enumeration.Checks
