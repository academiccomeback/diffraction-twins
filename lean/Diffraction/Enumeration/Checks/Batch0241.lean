import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (5, 7, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0212_4_8 : evaluate ⟨5,7,2⟩ ⟨4,5,2⟩ plan0212 4 8 = true := by decide +kernel
theorem block0212_5_18 : evaluate ⟨5,7,2⟩ ⟨4,5,2⟩ plan0212 5 18 = true := by decide +kernel
theorem block0212_6_38 : evaluate ⟨5,7,2⟩ ⟨4,5,2⟩ plan0212 6 38 = true := by decide +kernel
theorem block0212_6_39 : evaluate ⟨5,7,2⟩ ⟨4,5,2⟩ plan0212 6 39 = true := by decide +kernel
theorem block0212_4_10 : evaluate ⟨5,7,2⟩ ⟨4,5,2⟩ plan0212 4 10 = true := by decide +kernel
theorem block0212_4_11 : evaluate ⟨5,7,2⟩ ⟨4,5,2⟩ plan0212 4 11 = true := by decide +kernel
theorem block0212_3_6 : evaluate ⟨5,7,2⟩ ⟨4,5,2⟩ plan0212 3 6 = true := by decide +kernel
theorem block0212_3_7 : evaluate ⟨5,7,2⟩ ⟨4,5,2⟩ plan0212 3 7 = true := by decide +kernel
theorem block0242_5_0 : evaluate ⟨5,7,2⟩ ⟨3,3,1⟩ plan0242 5 0 = true := by decide +kernel
theorem block0242_6_2 : evaluate ⟨5,7,2⟩ ⟨3,3,1⟩ plan0242 6 2 = true := by decide +kernel
theorem block0242_7_6 : evaluate ⟨5,7,2⟩ ⟨3,3,1⟩ plan0242 7 6 = true := by decide +kernel
theorem block0242_7_7 : evaluate ⟨5,7,2⟩ ⟨3,3,1⟩ plan0242 7 7 = true := by decide +kernel
theorem block0242_4_1 : evaluate ⟨5,7,2⟩ ⟨3,3,1⟩ plan0242 4 1 = true := by decide +kernel
theorem block0242_6_8 : evaluate ⟨5,7,2⟩ ⟨3,3,1⟩ plan0242 6 8 = true := by decide +kernel
theorem block0242_11_288 : evaluate ⟨5,7,2⟩ ⟨3,3,1⟩ plan0242 11 288 = true := by decide +kernel
theorem block0242_11_289 : evaluate ⟨5,7,2⟩ ⟨3,3,1⟩ plan0242 11 289 = true := by decide +kernel
theorem block0242_10_145 : evaluate ⟨5,7,2⟩ ⟨3,3,1⟩ plan0242 10 145 = true := by decide +kernel
theorem block0242_9_73 : evaluate ⟨5,7,2⟩ ⟨3,3,1⟩ plan0242 9 73 = true := by decide +kernel
theorem block0242_8_37 : evaluate ⟨5,7,2⟩ ⟨3,3,1⟩ plan0242 8 37 = true := by decide +kernel
theorem block0242_7_19 : evaluate ⟨5,7,2⟩ ⟨3,3,1⟩ plan0242 7 19 = true := by decide +kernel
theorem block0242_5_5 : evaluate ⟨5,7,2⟩ ⟨3,3,1⟩ plan0242 5 5 = true := by decide +kernel
theorem block0242_6_12 : evaluate ⟨5,7,2⟩ ⟨3,3,1⟩ plan0242 6 12 = true := by decide +kernel
theorem block0242_9_104 : evaluate ⟨5,7,2⟩ ⟨3,3,1⟩ plan0242 9 104 = true := by decide +kernel
theorem block0242_9_105 : evaluate ⟨5,7,2⟩ ⟨3,3,1⟩ plan0242 9 105 = true := by decide +kernel
theorem block0242_8_53 : evaluate ⟨5,7,2⟩ ⟨3,3,1⟩ plan0242 8 53 = true := by decide +kernel
theorem block0242_7_27 : evaluate ⟨5,7,2⟩ ⟨3,3,1⟩ plan0242 7 27 = true := by decide +kernel
theorem block0242_5_7 : evaluate ⟨5,7,2⟩ ⟨3,3,1⟩ plan0242 5 7 = true := by decide +kernel

end Diffraction.Enumeration.Checks
