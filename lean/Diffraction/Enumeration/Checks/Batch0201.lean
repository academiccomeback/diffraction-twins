import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (8, 4, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0525_6_50 : evaluate ⟨8,4,2⟩ ⟨5,2,1⟩ plan0525 6 50 = true := by decide +kernel
theorem block0525_6_51 : evaluate ⟨8,4,2⟩ ⟨5,2,1⟩ plan0525 6 51 = true := by decide +kernel
theorem block0525_5_26 : evaluate ⟨8,4,2⟩ ⟨5,2,1⟩ plan0525 5 26 = true := by decide +kernel
theorem block0525_6_54 : evaluate ⟨8,4,2⟩ ⟨5,2,1⟩ plan0525 6 54 = true := by decide +kernel
theorem block0525_6_55 : evaluate ⟨8,4,2⟩ ⟨5,2,1⟩ plan0525 6 55 = true := by decide +kernel
theorem block0525_5_28 : evaluate ⟨8,4,2⟩ ⟨5,2,1⟩ plan0525 5 28 = true := by decide +kernel
theorem block0525_6_58 : evaluate ⟨8,4,2⟩ ⟨5,2,1⟩ plan0525 6 58 = true := by decide +kernel
theorem block0525_6_59 : evaluate ⟨8,4,2⟩ ⟨5,2,1⟩ plan0525 6 59 = true := by decide +kernel
theorem block0525_5_30 : evaluate ⟨8,4,2⟩ ⟨5,2,1⟩ plan0525 5 30 = true := by decide +kernel
theorem block0525_6_62 : evaluate ⟨8,4,2⟩ ⟨5,2,1⟩ plan0525 6 62 = true := by decide +kernel
theorem block0525_6_63 : evaluate ⟨8,4,2⟩ ⟨5,2,1⟩ plan0525 6 63 = true := by decide +kernel
theorem block0705_0_0 : evaluate ⟨8,4,2⟩ ⟨7,2,2⟩ plan0705 0 0 = true := by decide +kernel
theorem block0726_0_0 : evaluate ⟨8,4,2⟩ ⟨3,3,1⟩ plan0726 0 0 = true := by decide +kernel
theorem block0795_0_0 : evaluate ⟨8,4,2⟩ ⟨6,2,2⟩ plan0795 0 0 = true := by decide +kernel
theorem block0798_1_0 : evaluate ⟨8,4,2⟩ ⟨4,3,1⟩ plan0798 1 0 = true := by decide +kernel
theorem block0798_2_2 : evaluate ⟨8,4,2⟩ ⟨4,3,1⟩ plan0798 2 2 = true := by decide +kernel
theorem block0798_2_3 : evaluate ⟨8,4,2⟩ ⟨4,3,1⟩ plan0798 2 3 = true := by decide +kernel
theorem block0826_0_0 : evaluate ⟨8,4,2⟩ ⟨4,4,2⟩ plan0826 0 0 = true := by decide +kernel
theorem block0831_0_0 : evaluate ⟨8,4,2⟩ ⟨6,1,1⟩ plan0831 0 0 = true := by decide +kernel
theorem block0919_1_0 : evaluate ⟨8,4,2⟩ ⟨4,3,2⟩ plan0919 1 0 = true := by decide +kernel
theorem block0919_1_1 : evaluate ⟨8,4,2⟩ ⟨4,3,2⟩ plan0919 1 1 = true := by decide +kernel
theorem block0920_1_0 : evaluate ⟨8,4,2⟩ ⟨5,2,2⟩ plan0920 1 0 = true := by decide +kernel
theorem block0920_1_1 : evaluate ⟨8,4,2⟩ ⟨5,2,2⟩ plan0920 1 1 = true := by decide +kernel
theorem block0933_3_0 : evaluate ⟨8,4,2⟩ ⟨5,3,1⟩ plan0933 3 0 = true := by decide +kernel
theorem block0933_3_1 : evaluate ⟨8,4,2⟩ ⟨5,3,1⟩ plan0933 3 1 = true := by decide +kernel

end Diffraction.Enumeration.Checks
