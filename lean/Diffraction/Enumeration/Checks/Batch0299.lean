import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (7, 5, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0680_3_6 : evaluate ⟨7,5,2⟩ ⟨4,3,2⟩ plan0680 3 6 = true := by decide +kernel
theorem block0680_3_7 : evaluate ⟨7,5,2⟩ ⟨4,3,2⟩ plan0680 3 7 = true := by decide +kernel
theorem block0698_5_0 : evaluate ⟨7,5,2⟩ ⟨5,3,1⟩ plan0698 5 0 = true := by decide +kernel
theorem block0698_6_2 : evaluate ⟨7,5,2⟩ ⟨5,3,1⟩ plan0698 6 2 = true := by decide +kernel
theorem block0698_6_3 : evaluate ⟨7,5,2⟩ ⟨5,3,1⟩ plan0698 6 3 = true := by decide +kernel
theorem block0698_5_2 : evaluate ⟨7,5,2⟩ ⟨5,3,1⟩ plan0698 5 2 = true := by decide +kernel
theorem block0698_6_6 : evaluate ⟨7,5,2⟩ ⟨5,3,1⟩ plan0698 6 6 = true := by decide +kernel
theorem block0698_6_7 : evaluate ⟨7,5,2⟩ ⟨5,3,1⟩ plan0698 6 7 = true := by decide +kernel
theorem block0698_5_4 : evaluate ⟨7,5,2⟩ ⟨5,3,1⟩ plan0698 5 4 = true := by decide +kernel
theorem block0698_6_10 : evaluate ⟨7,5,2⟩ ⟨5,3,1⟩ plan0698 6 10 = true := by decide +kernel
theorem block0698_6_11 : evaluate ⟨7,5,2⟩ ⟨5,3,1⟩ plan0698 6 11 = true := by decide +kernel
theorem block0698_5_6 : evaluate ⟨7,5,2⟩ ⟨5,3,1⟩ plan0698 5 6 = true := by decide +kernel
theorem block0698_6_14 : evaluate ⟨7,5,2⟩ ⟨5,3,1⟩ plan0698 6 14 = true := by decide +kernel
theorem block0698_6_15 : evaluate ⟨7,5,2⟩ ⟨5,3,1⟩ plan0698 6 15 = true := by decide +kernel
theorem block0698_5_8 : evaluate ⟨7,5,2⟩ ⟨5,3,1⟩ plan0698 5 8 = true := by decide +kernel
theorem block0698_6_18 : evaluate ⟨7,5,2⟩ ⟨5,3,1⟩ plan0698 6 18 = true := by decide +kernel
theorem block0698_6_19 : evaluate ⟨7,5,2⟩ ⟨5,3,1⟩ plan0698 6 19 = true := by decide +kernel
theorem block0698_5_10 : evaluate ⟨7,5,2⟩ ⟨5,3,1⟩ plan0698 5 10 = true := by decide +kernel
theorem block0698_6_22 : evaluate ⟨7,5,2⟩ ⟨5,3,1⟩ plan0698 6 22 = true := by decide +kernel
theorem block0698_6_23 : evaluate ⟨7,5,2⟩ ⟨5,3,1⟩ plan0698 6 23 = true := by decide +kernel

end Diffraction.Enumeration.Checks
