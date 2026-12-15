import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (7, 7, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0635_3_2 : evaluate ⟨7,7,1⟩ ⟨4,2,1⟩ plan0635 3 2 = true := by decide +kernel
theorem block0635_3_3 : evaluate ⟨7,7,1⟩ ⟨4,2,1⟩ plan0635 3 3 = true := by decide +kernel
theorem block0635_3_4 : evaluate ⟨7,7,1⟩ ⟨4,2,1⟩ plan0635 3 4 = true := by decide +kernel
theorem block0635_3_5 : evaluate ⟨7,7,1⟩ ⟨4,2,1⟩ plan0635 3 5 = true := by decide +kernel
theorem block0635_2_3 : evaluate ⟨7,7,1⟩ ⟨4,2,1⟩ plan0635 2 3 = true := by decide +kernel
theorem block0636_1_0 : evaluate ⟨7,7,1⟩ ⟨5,6,1⟩ plan0636 1 0 = true := by decide +kernel
theorem block0636_2_2 : evaluate ⟨7,7,1⟩ ⟨5,6,1⟩ plan0636 2 2 = true := by decide +kernel
theorem block0636_2_3 : evaluate ⟨7,7,1⟩ ⟨5,6,1⟩ plan0636 2 3 = true := by decide +kernel
theorem block0780_5_0 : evaluate ⟨7,7,1⟩ ⟨4,3,1⟩ plan0780 5 0 = true := by decide +kernel
theorem block0780_6_2 : evaluate ⟨7,7,1⟩ ⟨4,3,1⟩ plan0780 6 2 = true := by decide +kernel
theorem block0780_6_3 : evaluate ⟨7,7,1⟩ ⟨4,3,1⟩ plan0780 6 3 = true := by decide +kernel
theorem block0780_6_4 : evaluate ⟨7,7,1⟩ ⟨4,3,1⟩ plan0780 6 4 = true := by decide +kernel
theorem block0780_6_5 : evaluate ⟨7,7,1⟩ ⟨4,3,1⟩ plan0780 6 5 = true := by decide +kernel
theorem block0780_6_6 : evaluate ⟨7,7,1⟩ ⟨4,3,1⟩ plan0780 6 6 = true := by decide +kernel
theorem block0780_6_7 : evaluate ⟨7,7,1⟩ ⟨4,3,1⟩ plan0780 6 7 = true := by decide +kernel
theorem block0780_5_4 : evaluate ⟨7,7,1⟩ ⟨4,3,1⟩ plan0780 5 4 = true := by decide +kernel
theorem block0780_6_10 : evaluate ⟨7,7,1⟩ ⟨4,3,1⟩ plan0780 6 10 = true := by decide +kernel
theorem block0780_6_11 : evaluate ⟨7,7,1⟩ ⟨4,3,1⟩ plan0780 6 11 = true := by decide +kernel
theorem block0780_6_12 : evaluate ⟨7,7,1⟩ ⟨4,3,1⟩ plan0780 6 12 = true := by decide +kernel
theorem block0780_6_13 : evaluate ⟨7,7,1⟩ ⟨4,3,1⟩ plan0780 6 13 = true := by decide +kernel
theorem block0780_5_7 : evaluate ⟨7,7,1⟩ ⟨4,3,1⟩ plan0780 5 7 = true := by decide +kernel
theorem block0780_5_8 : evaluate ⟨7,7,1⟩ ⟨4,3,1⟩ plan0780 5 8 = true := by decide +kernel

end Diffraction.Enumeration.Checks
