import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (8, 4, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block1184_4_4 : evaluate ⟨8,4,2⟩ ⟨7,3,1⟩ plan1184 4 4 = true := by decide +kernel
theorem block1184_4_5 : evaluate ⟨8,4,2⟩ ⟨7,3,1⟩ plan1184 4 5 = true := by decide +kernel
theorem block1184_4_6 : evaluate ⟨8,4,2⟩ ⟨7,3,1⟩ plan1184 4 6 = true := by decide +kernel
theorem block1184_4_7 : evaluate ⟨8,4,2⟩ ⟨7,3,1⟩ plan1184 4 7 = true := by decide +kernel
theorem block1184_4_8 : evaluate ⟨8,4,2⟩ ⟨7,3,1⟩ plan1184 4 8 = true := by decide +kernel
theorem block1184_5_18 : evaluate ⟨8,4,2⟩ ⟨7,3,1⟩ plan1184 5 18 = true := by decide +kernel
theorem block1184_5_19 : evaluate ⟨8,4,2⟩ ⟨7,3,1⟩ plan1184 5 19 = true := by decide +kernel
theorem block1184_5_20 : evaluate ⟨8,4,2⟩ ⟨7,3,1⟩ plan1184 5 20 = true := by decide +kernel
theorem block1184_5_21 : evaluate ⟨8,4,2⟩ ⟨7,3,1⟩ plan1184 5 21 = true := by decide +kernel
theorem block1184_5_22 : evaluate ⟨8,4,2⟩ ⟨7,3,1⟩ plan1184 5 22 = true := by decide +kernel
theorem block1184_5_23 : evaluate ⟨8,4,2⟩ ⟨7,3,1⟩ plan1184 5 23 = true := by decide +kernel
theorem block1184_5_24 : evaluate ⟨8,4,2⟩ ⟨7,3,1⟩ plan1184 5 24 = true := by decide +kernel
theorem block1184_5_25 : evaluate ⟨8,4,2⟩ ⟨7,3,1⟩ plan1184 5 25 = true := by decide +kernel
theorem block1184_5_26 : evaluate ⟨8,4,2⟩ ⟨7,3,1⟩ plan1184 5 26 = true := by decide +kernel
theorem block1184_5_27 : evaluate ⟨8,4,2⟩ ⟨7,3,1⟩ plan1184 5 27 = true := by decide +kernel
theorem block1184_5_28 : evaluate ⟨8,4,2⟩ ⟨7,3,1⟩ plan1184 5 28 = true := by decide +kernel
theorem block1184_5_29 : evaluate ⟨8,4,2⟩ ⟨7,3,1⟩ plan1184 5 29 = true := by decide +kernel
theorem block1184_5_30 : evaluate ⟨8,4,2⟩ ⟨7,3,1⟩ plan1184 5 30 = true := by decide +kernel
theorem block1184_5_31 : evaluate ⟨8,4,2⟩ ⟨7,3,1⟩ plan1184 5 31 = true := by decide +kernel
theorem block1259_0_0 : evaluate ⟨8,4,2⟩ ⟨6,4,1⟩ plan1259 0 0 = true := by decide +kernel
theorem block1267_0_0 : evaluate ⟨8,4,2⟩ ⟨4,1,2⟩ plan1267 0 0 = true := by decide +kernel
theorem block1342_0_0 : evaluate ⟨8,4,2⟩ ⟨8,3,1⟩ plan1342 0 0 = true := by decide +kernel
theorem block1421_0_0 : evaluate ⟨8,4,2⟩ ⟨3,3,2⟩ plan1421 0 0 = true := by decide +kernel
theorem block1447_1_0 : evaluate ⟨8,4,2⟩ ⟨7,2,1⟩ plan1447 1 0 = true := by decide +kernel
theorem block1447_2_2 : evaluate ⟨8,4,2⟩ ⟨7,2,1⟩ plan1447 2 2 = true := by decide +kernel
theorem block1447_2_3 : evaluate ⟨8,4,2⟩ ⟨7,2,1⟩ plan1447 2 3 = true := by decide +kernel
theorem block1509_0_0 : evaluate ⟨8,4,2⟩ ⟨5,4,1⟩ plan1509 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
