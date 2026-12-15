import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (8, 3, 3). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0032_10_892 : evaluate ⟨8,3,3⟩ ⟨4,1,1⟩ plan0032 10 892 = true := by decide +kernel
theorem block0032_10_893 : evaluate ⟨8,3,3⟩ ⟨4,1,1⟩ plan0032 10 893 = true := by decide +kernel
theorem block0032_10_894 : evaluate ⟨8,3,3⟩ ⟨4,1,1⟩ plan0032 10 894 = true := by decide +kernel
theorem block0032_10_895 : evaluate ⟨8,3,3⟩ ⟨4,1,1⟩ plan0032 10 895 = true := by decide +kernel
theorem block0032_3_7 : evaluate ⟨8,3,3⟩ ⟨4,1,1⟩ plan0032 3 7 = true := by decide +kernel
theorem block0108_1_0 : evaluate ⟨8,3,3⟩ ⟨7,2,3⟩ plan0108 1 0 = true := by decide +kernel
theorem block0108_2_2 : evaluate ⟨8,3,3⟩ ⟨7,2,3⟩ plan0108 2 2 = true := by decide +kernel
theorem block0108_3_6 : evaluate ⟨8,3,3⟩ ⟨7,2,3⟩ plan0108 3 6 = true := by decide +kernel
theorem block0108_3_7 : evaluate ⟨8,3,3⟩ ⟨7,2,3⟩ plan0108 3 7 = true := by decide +kernel
theorem block0109_1_0 : evaluate ⟨8,3,3⟩ ⟨7,3,2⟩ plan0109 1 0 = true := by decide +kernel
theorem block0109_2_2 : evaluate ⟨8,3,3⟩ ⟨7,3,2⟩ plan0109 2 2 = true := by decide +kernel
theorem block0109_3_6 : evaluate ⟨8,3,3⟩ ⟨7,3,2⟩ plan0109 3 6 = true := by decide +kernel
theorem block0109_3_7 : evaluate ⟨8,3,3⟩ ⟨7,3,2⟩ plan0109 3 7 = true := by decide +kernel
theorem block0114_3_0 : evaluate ⟨8,3,3⟩ ⟨3,1,2⟩ plan0114 3 0 = true := by decide +kernel
theorem block0114_4_2 : evaluate ⟨8,3,3⟩ ⟨3,1,2⟩ plan0114 4 2 = true := by decide +kernel
theorem block0114_5_6 : evaluate ⟨8,3,3⟩ ⟨3,1,2⟩ plan0114 5 6 = true := by decide +kernel
theorem block0114_5_7 : evaluate ⟨8,3,3⟩ ⟨3,1,2⟩ plan0114 5 7 = true := by decide +kernel
theorem block0114_3_2 : evaluate ⟨8,3,3⟩ ⟨3,1,2⟩ plan0114 3 2 = true := by decide +kernel
theorem block0114_5_12 : evaluate ⟨8,3,3⟩ ⟨3,1,2⟩ plan0114 5 12 = true := by decide +kernel
theorem block0114_5_13 : evaluate ⟨8,3,3⟩ ⟨3,1,2⟩ plan0114 5 13 = true := by decide +kernel
theorem block0114_4_7 : evaluate ⟨8,3,3⟩ ⟨3,1,2⟩ plan0114 4 7 = true := by decide +kernel
theorem block0114_4_8 : evaluate ⟨8,3,3⟩ ⟨3,1,2⟩ plan0114 4 8 = true := by decide +kernel
theorem block0114_5_18 : evaluate ⟨8,3,3⟩ ⟨3,1,2⟩ plan0114 5 18 = true := by decide +kernel
theorem block0114_5_19 : evaluate ⟨8,3,3⟩ ⟨3,1,2⟩ plan0114 5 19 = true := by decide +kernel
theorem block0114_3_5 : evaluate ⟨8,3,3⟩ ⟨3,1,2⟩ plan0114 3 5 = true := by decide +kernel
theorem block0114_6_48 : evaluate ⟨8,3,3⟩ ⟨3,1,2⟩ plan0114 6 48 = true := by decide +kernel
theorem block0114_6_49 : evaluate ⟨8,3,3⟩ ⟨3,1,2⟩ plan0114 6 49 = true := by decide +kernel

end Diffraction.Enumeration.Checks
