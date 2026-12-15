import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (9, 6, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0185_3_4 : evaluate ⟨9,6,1⟩ ⟨7,5,1⟩ plan0185 3 4 = true := by decide +kernel
theorem block0185_3_5 : evaluate ⟨9,6,1⟩ ⟨7,5,1⟩ plan0185 3 5 = true := by decide +kernel
theorem block0185_4_12 : evaluate ⟨9,6,1⟩ ⟨7,5,1⟩ plan0185 4 12 = true := by decide +kernel
theorem block0185_4_13 : evaluate ⟨9,6,1⟩ ⟨7,5,1⟩ plan0185 4 13 = true := by decide +kernel
theorem block0185_3_7 : evaluate ⟨9,6,1⟩ ⟨7,5,1⟩ plan0185 3 7 = true := by decide +kernel
theorem block0306_1_0 : evaluate ⟨9,6,1⟩ ⟨3,3,1⟩ plan0306 1 0 = true := by decide +kernel
theorem block0306_1_1 : evaluate ⟨9,6,1⟩ ⟨3,3,1⟩ plan0306 1 1 = true := by decide +kernel
theorem block0307_1_0 : evaluate ⟨9,6,1⟩ ⟨8,4,1⟩ plan0307 1 0 = true := by decide +kernel
theorem block0307_1_1 : evaluate ⟨9,6,1⟩ ⟨8,4,1⟩ plan0307 1 1 = true := by decide +kernel
theorem block0400_0_0 : evaluate ⟨9,6,1⟩ ⟨6,6,1⟩ plan0400 0 0 = true := by decide +kernel
theorem block0404_0_0 : evaluate ⟨9,6,1⟩ ⟨5,1,1⟩ plan0404 0 0 = true := by decide +kernel
theorem block0410_3_0 : evaluate ⟨9,6,1⟩ ⟨4,3,1⟩ plan0410 3 0 = true := by decide +kernel
theorem block0410_4_2 : evaluate ⟨9,6,1⟩ ⟨4,3,1⟩ plan0410 4 2 = true := by decide +kernel
theorem block0410_4_3 : evaluate ⟨9,6,1⟩ ⟨4,3,1⟩ plan0410 4 3 = true := by decide +kernel
theorem block0410_3_2 : evaluate ⟨9,6,1⟩ ⟨4,3,1⟩ plan0410 3 2 = true := by decide +kernel
theorem block0410_4_6 : evaluate ⟨9,6,1⟩ ⟨4,3,1⟩ plan0410 4 6 = true := by decide +kernel
theorem block0410_4_7 : evaluate ⟨9,6,1⟩ ⟨4,3,1⟩ plan0410 4 7 = true := by decide +kernel
theorem block0410_4_8 : evaluate ⟨9,6,1⟩ ⟨4,3,1⟩ plan0410 4 8 = true := by decide +kernel
theorem block0410_4_9 : evaluate ⟨9,6,1⟩ ⟨4,3,1⟩ plan0410 4 9 = true := by decide +kernel
theorem block0410_4_10 : evaluate ⟨9,6,1⟩ ⟨4,3,1⟩ plan0410 4 10 = true := by decide +kernel
theorem block0410_4_11 : evaluate ⟨9,6,1⟩ ⟨4,3,1⟩ plan0410 4 11 = true := by decide +kernel
theorem block0410_4_12 : evaluate ⟨9,6,1⟩ ⟨4,3,1⟩ plan0410 4 12 = true := by decide +kernel
theorem block0410_4_13 : evaluate ⟨9,6,1⟩ ⟨4,3,1⟩ plan0410 4 13 = true := by decide +kernel
theorem block0410_4_14 : evaluate ⟨9,6,1⟩ ⟨4,3,1⟩ plan0410 4 14 = true := by decide +kernel

end Diffraction.Enumeration.Checks
