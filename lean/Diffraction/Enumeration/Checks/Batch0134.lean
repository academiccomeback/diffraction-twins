import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (5, 11, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0777_6_24 : evaluate ⟨5,11,1⟩ ⟨4,5,1⟩ plan0777 6 24 = true := by decide +kernel
theorem block0777_6_25 : evaluate ⟨5,11,1⟩ ⟨4,5,1⟩ plan0777 6 25 = true := by decide +kernel
theorem block0777_5_13 : evaluate ⟨5,11,1⟩ ⟨4,5,1⟩ plan0777 5 13 = true := by decide +kernel
theorem block0777_4_7 : evaluate ⟨5,11,1⟩ ⟨4,5,1⟩ plan0777 4 7 = true := by decide +kernel
theorem block0777_4_8 : evaluate ⟨5,11,1⟩ ⟨4,5,1⟩ plan0777 4 8 = true := by decide +kernel
theorem block0777_6_36 : evaluate ⟨5,11,1⟩ ⟨4,5,1⟩ plan0777 6 36 = true := by decide +kernel
theorem block0777_6_37 : evaluate ⟨5,11,1⟩ ⟨4,5,1⟩ plan0777 6 37 = true := by decide +kernel
theorem block0777_5_19 : evaluate ⟨5,11,1⟩ ⟨4,5,1⟩ plan0777 5 19 = true := by decide +kernel
theorem block0777_6_40 : evaluate ⟨5,11,1⟩ ⟨4,5,1⟩ plan0777 6 40 = true := by decide +kernel
theorem block0777_6_41 : evaluate ⟨5,11,1⟩ ⟨4,5,1⟩ plan0777 6 41 = true := by decide +kernel
theorem block0777_5_21 : evaluate ⟨5,11,1⟩ ⟨4,5,1⟩ plan0777 5 21 = true := by decide +kernel
theorem block0777_4_11 : evaluate ⟨5,11,1⟩ ⟨4,5,1⟩ plan0777 4 11 = true := by decide +kernel
theorem block0777_3_6 : evaluate ⟨5,11,1⟩ ⟨4,5,1⟩ plan0777 3 6 = true := by decide +kernel
theorem block0777_4_14 : evaluate ⟨5,11,1⟩ ⟨4,5,1⟩ plan0777 4 14 = true := by decide +kernel
theorem block0777_4_15 : evaluate ⟨5,11,1⟩ ⟨4,5,1⟩ plan0777 4 15 = true := by decide +kernel
theorem block0851_2_0 : evaluate ⟨5,11,1⟩ ⟨3,8,1⟩ plan0851 2 0 = true := by decide +kernel
theorem block0851_3_2 : evaluate ⟨5,11,1⟩ ⟨3,8,1⟩ plan0851 3 2 = true := by decide +kernel
theorem block0851_4_6 : evaluate ⟨5,11,1⟩ ⟨3,8,1⟩ plan0851 4 6 = true := by decide +kernel
theorem block0851_4_7 : evaluate ⟨5,11,1⟩ ⟨3,8,1⟩ plan0851 4 7 = true := by decide +kernel
theorem block0851_3_4 : evaluate ⟨5,11,1⟩ ⟨3,8,1⟩ plan0851 3 4 = true := by decide +kernel
theorem block0851_3_5 : evaluate ⟨5,11,1⟩ ⟨3,8,1⟩ plan0851 3 5 = true := by decide +kernel
theorem block0851_3_6 : evaluate ⟨5,11,1⟩ ⟨3,8,1⟩ plan0851 3 6 = true := by decide +kernel
theorem block0851_3_7 : evaluate ⟨5,11,1⟩ ⟨3,8,1⟩ plan0851 3 7 = true := by decide +kernel
theorem block0852_2_0 : evaluate ⟨5,11,1⟩ ⟨4,4,1⟩ plan0852 2 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
