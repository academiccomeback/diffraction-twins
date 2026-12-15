import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (9, 4, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0510_4_2 : evaluate ⟨9,4,2⟩ ⟨5,3,1⟩ plan0510 4 2 = true := by decide +kernel
theorem block0510_4_3 : evaluate ⟨9,4,2⟩ ⟨5,3,1⟩ plan0510 4 3 = true := by decide +kernel
theorem block0510_4_4 : evaluate ⟨9,4,2⟩ ⟨5,3,1⟩ plan0510 4 4 = true := by decide +kernel
theorem block0510_4_5 : evaluate ⟨9,4,2⟩ ⟨5,3,1⟩ plan0510 4 5 = true := by decide +kernel
theorem block0510_4_6 : evaluate ⟨9,4,2⟩ ⟨5,3,1⟩ plan0510 4 6 = true := by decide +kernel
theorem block0510_4_7 : evaluate ⟨9,4,2⟩ ⟨5,3,1⟩ plan0510 4 7 = true := by decide +kernel
theorem block0510_5_16 : evaluate ⟨9,4,2⟩ ⟨5,3,1⟩ plan0510 5 16 = true := by decide +kernel
theorem block0510_6_34 : evaluate ⟨9,4,2⟩ ⟨5,3,1⟩ plan0510 6 34 = true := by decide +kernel
theorem block0510_6_35 : evaluate ⟨9,4,2⟩ ⟨5,3,1⟩ plan0510 6 35 = true := by decide +kernel
theorem block0510_5_18 : evaluate ⟨9,4,2⟩ ⟨5,3,1⟩ plan0510 5 18 = true := by decide +kernel
theorem block0510_6_38 : evaluate ⟨9,4,2⟩ ⟨5,3,1⟩ plan0510 6 38 = true := by decide +kernel
theorem block0510_6_39 : evaluate ⟨9,4,2⟩ ⟨5,3,1⟩ plan0510 6 39 = true := by decide +kernel
theorem block0510_5_20 : evaluate ⟨9,4,2⟩ ⟨5,3,1⟩ plan0510 5 20 = true := by decide +kernel
theorem block0510_6_42 : evaluate ⟨9,4,2⟩ ⟨5,3,1⟩ plan0510 6 42 = true := by decide +kernel
theorem block0510_6_43 : evaluate ⟨9,4,2⟩ ⟨5,3,1⟩ plan0510 6 43 = true := by decide +kernel
theorem block0510_5_22 : evaluate ⟨9,4,2⟩ ⟨5,3,1⟩ plan0510 5 22 = true := by decide +kernel
theorem block0510_6_46 : evaluate ⟨9,4,2⟩ ⟨5,3,1⟩ plan0510 6 46 = true := by decide +kernel
theorem block0510_6_47 : evaluate ⟨9,4,2⟩ ⟨5,3,1⟩ plan0510 6 47 = true := by decide +kernel
theorem block0510_5_24 : evaluate ⟨9,4,2⟩ ⟨5,3,1⟩ plan0510 5 24 = true := by decide +kernel
theorem block0510_6_50 : evaluate ⟨9,4,2⟩ ⟨5,3,1⟩ plan0510 6 50 = true := by decide +kernel
theorem block0510_6_51 : evaluate ⟨9,4,2⟩ ⟨5,3,1⟩ plan0510 6 51 = true := by decide +kernel

end Diffraction.Enumeration.Checks
