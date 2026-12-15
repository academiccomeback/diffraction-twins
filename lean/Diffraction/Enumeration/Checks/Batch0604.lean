import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (12, 3, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0557_0_0 : evaluate ⟨12,3,2⟩ ⟨5,3,2⟩ plan0557 0 0 = true := by decide +kernel
theorem block0561_1_0 : evaluate ⟨12,3,2⟩ ⟨9,1,1⟩ plan0561 1 0 = true := by decide +kernel
theorem block0561_3_4 : evaluate ⟨12,3,2⟩ ⟨9,1,1⟩ plan0561 3 4 = true := by decide +kernel
theorem block0561_3_5 : evaluate ⟨12,3,2⟩ ⟨9,1,1⟩ plan0561 3 5 = true := by decide +kernel
theorem block0561_2_3 : evaluate ⟨12,3,2⟩ ⟨9,1,1⟩ plan0561 2 3 = true := by decide +kernel
theorem block0587_1_0 : evaluate ⟨12,3,2⟩ ⟨8,3,1⟩ plan0587 1 0 = true := by decide +kernel
theorem block0587_2_2 : evaluate ⟨12,3,2⟩ ⟨8,3,1⟩ plan0587 2 2 = true := by decide +kernel
theorem block0587_2_3 : evaluate ⟨12,3,2⟩ ⟨8,3,1⟩ plan0587 2 3 = true := by decide +kernel
theorem block0589_2_0 : evaluate ⟨12,3,2⟩ ⟨6,1,2⟩ plan0589 2 0 = true := by decide +kernel
theorem block0589_2_1 : evaluate ⟨12,3,2⟩ ⟨6,1,2⟩ plan0589 2 1 = true := by decide +kernel
theorem block0589_3_4 : evaluate ⟨12,3,2⟩ ⟨6,1,2⟩ plan0589 3 4 = true := by decide +kernel
theorem block0589_3_5 : evaluate ⟨12,3,2⟩ ⟨6,1,2⟩ plan0589 3 5 = true := by decide +kernel
theorem block0589_3_6 : evaluate ⟨12,3,2⟩ ⟨6,1,2⟩ plan0589 3 6 = true := by decide +kernel
theorem block0589_3_7 : evaluate ⟨12,3,2⟩ ⟨6,1,2⟩ plan0589 3 7 = true := by decide +kernel
theorem block0675_4_0 : evaluate ⟨12,3,2⟩ ⟨4,2,2⟩ plan0675 4 0 = true := by decide +kernel
theorem block0675_4_1 : evaluate ⟨12,3,2⟩ ⟨4,2,2⟩ plan0675 4 1 = true := by decide +kernel
theorem block0675_4_2 : evaluate ⟨12,3,2⟩ ⟨4,2,2⟩ plan0675 4 2 = true := by decide +kernel
theorem block0675_4_3 : evaluate ⟨12,3,2⟩ ⟨4,2,2⟩ plan0675 4 3 = true := by decide +kernel
theorem block0675_4_4 : evaluate ⟨12,3,2⟩ ⟨4,2,2⟩ plan0675 4 4 = true := by decide +kernel
theorem block0675_4_5 : evaluate ⟨12,3,2⟩ ⟨4,2,2⟩ plan0675 4 5 = true := by decide +kernel
theorem block0675_4_6 : evaluate ⟨12,3,2⟩ ⟨4,2,2⟩ plan0675 4 6 = true := by decide +kernel
theorem block0675_4_7 : evaluate ⟨12,3,2⟩ ⟨4,2,2⟩ plan0675 4 7 = true := by decide +kernel

end Diffraction.Enumeration.Checks
