import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (8, 6, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0304_2_0 : evaluate ⟨8,6,1⟩ ⟨3,2,1⟩ plan0304 2 0 = true := by decide +kernel
theorem block0304_2_1 : evaluate ⟨8,6,1⟩ ⟨3,2,1⟩ plan0304 2 1 = true := by decide +kernel
theorem block0304_2_2 : evaluate ⟨8,6,1⟩ ⟨3,2,1⟩ plan0304 2 2 = true := by decide +kernel
theorem block0304_2_3 : evaluate ⟨8,6,1⟩ ⟨3,2,1⟩ plan0304 2 3 = true := by decide +kernel
theorem block0305_0_0 : evaluate ⟨8,6,1⟩ ⟨7,5,1⟩ plan0305 0 0 = true := by decide +kernel
theorem block0452_0_0 : evaluate ⟨8,6,1⟩ ⟨4,1,1⟩ plan0452 0 0 = true := by decide +kernel
theorem block0575_3_0 : evaluate ⟨8,6,1⟩ ⟨4,2,1⟩ plan0575 3 0 = true := by decide +kernel
theorem block0575_3_1 : evaluate ⟨8,6,1⟩ ⟨4,2,1⟩ plan0575 3 1 = true := by decide +kernel
theorem block0575_3_2 : evaluate ⟨8,6,1⟩ ⟨4,2,1⟩ plan0575 3 2 = true := by decide +kernel
theorem block0575_3_3 : evaluate ⟨8,6,1⟩ ⟨4,2,1⟩ plan0575 3 3 = true := by decide +kernel
theorem block0575_3_4 : evaluate ⟨8,6,1⟩ ⟨4,2,1⟩ plan0575 3 4 = true := by decide +kernel
theorem block0575_3_5 : evaluate ⟨8,6,1⟩ ⟨4,2,1⟩ plan0575 3 5 = true := by decide +kernel
theorem block0575_3_6 : evaluate ⟨8,6,1⟩ ⟨4,2,1⟩ plan0575 3 6 = true := by decide +kernel
theorem block0575_3_7 : evaluate ⟨8,6,1⟩ ⟨4,2,1⟩ plan0575 3 7 = true := by decide +kernel
theorem block0576_1_0 : evaluate ⟨8,6,1⟩ ⟨6,5,1⟩ plan0576 1 0 = true := by decide +kernel
theorem block0576_1_1 : evaluate ⟨8,6,1⟩ ⟨6,5,1⟩ plan0576 1 1 = true := by decide +kernel
theorem block0637_0_0 : evaluate ⟨8,6,1⟩ ⟨3,3,1⟩ plan0637 0 0 = true := by decide +kernel
theorem block0638_0_0 : evaluate ⟨8,6,1⟩ ⟨7,4,1⟩ plan0638 0 0 = true := by decide +kernel
theorem block0782_3_0 : evaluate ⟨8,6,1⟩ ⟨4,3,1⟩ plan0782 3 0 = true := by decide +kernel
theorem block0782_3_1 : evaluate ⟨8,6,1⟩ ⟨4,3,1⟩ plan0782 3 1 = true := by decide +kernel
theorem block0782_3_2 : evaluate ⟨8,6,1⟩ ⟨4,3,1⟩ plan0782 3 2 = true := by decide +kernel
theorem block0782_3_3 : evaluate ⟨8,6,1⟩ ⟨4,3,1⟩ plan0782 3 3 = true := by decide +kernel
theorem block0782_3_4 : evaluate ⟨8,6,1⟩ ⟨4,3,1⟩ plan0782 3 4 = true := by decide +kernel
theorem block0782_3_5 : evaluate ⟨8,6,1⟩ ⟨4,3,1⟩ plan0782 3 5 = true := by decide +kernel
theorem block0782_3_6 : evaluate ⟨8,6,1⟩ ⟨4,3,1⟩ plan0782 3 6 = true := by decide +kernel
theorem block0782_3_7 : evaluate ⟨8,6,1⟩ ⟨4,3,1⟩ plan0782 3 7 = true := by decide +kernel

end Diffraction.Enumeration.Checks
