import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (8, 4, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block1015_0_0 : evaluate ⟨8,4,2⟩ ⟨3,1,2⟩ plan1015 0 0 = true := by decide +kernel
theorem block1073_2_0 : evaluate ⟨8,4,2⟩ ⟨4,2,2⟩ plan1073 2 0 = true := by decide +kernel
theorem block1073_2_1 : evaluate ⟨8,4,2⟩ ⟨4,2,2⟩ plan1073 2 1 = true := by decide +kernel
theorem block1073_3_4 : evaluate ⟨8,4,2⟩ ⟨4,2,2⟩ plan1073 3 4 = true := by decide +kernel
theorem block1073_3_5 : evaluate ⟨8,4,2⟩ ⟨4,2,2⟩ plan1073 3 5 = true := by decide +kernel
theorem block1073_3_6 : evaluate ⟨8,4,2⟩ ⟨4,2,2⟩ plan1073 3 6 = true := by decide +kernel
theorem block1073_3_7 : evaluate ⟨8,4,2⟩ ⟨4,2,2⟩ plan1073 3 7 = true := by decide +kernel
theorem block1078_4_0 : evaluate ⟨8,4,2⟩ ⟨6,3,1⟩ plan1078 4 0 = true := by decide +kernel
theorem block1078_4_1 : evaluate ⟨8,4,2⟩ ⟨6,3,1⟩ plan1078 4 1 = true := by decide +kernel
theorem block1078_4_2 : evaluate ⟨8,4,2⟩ ⟨6,3,1⟩ plan1078 4 2 = true := by decide +kernel
theorem block1078_4_3 : evaluate ⟨8,4,2⟩ ⟨6,3,1⟩ plan1078 4 3 = true := by decide +kernel
theorem block1078_4_4 : evaluate ⟨8,4,2⟩ ⟨6,3,1⟩ plan1078 4 4 = true := by decide +kernel
theorem block1078_4_5 : evaluate ⟨8,4,2⟩ ⟨6,3,1⟩ plan1078 4 5 = true := by decide +kernel
theorem block1078_4_6 : evaluate ⟨8,4,2⟩ ⟨6,3,1⟩ plan1078 4 6 = true := by decide +kernel
theorem block1078_4_7 : evaluate ⟨8,4,2⟩ ⟨6,3,1⟩ plan1078 4 7 = true := by decide +kernel
theorem block1078_5_16 : evaluate ⟨8,4,2⟩ ⟨6,3,1⟩ plan1078 5 16 = true := by decide +kernel
theorem block1078_5_17 : evaluate ⟨8,4,2⟩ ⟨6,3,1⟩ plan1078 5 17 = true := by decide +kernel
theorem block1078_5_18 : evaluate ⟨8,4,2⟩ ⟨6,3,1⟩ plan1078 5 18 = true := by decide +kernel
theorem block1078_5_19 : evaluate ⟨8,4,2⟩ ⟨6,3,1⟩ plan1078 5 19 = true := by decide +kernel
theorem block1078_5_20 : evaluate ⟨8,4,2⟩ ⟨6,3,1⟩ plan1078 5 20 = true := by decide +kernel
theorem block1078_5_21 : evaluate ⟨8,4,2⟩ ⟨6,3,1⟩ plan1078 5 21 = true := by decide +kernel
theorem block1078_5_22 : evaluate ⟨8,4,2⟩ ⟨6,3,1⟩ plan1078 5 22 = true := by decide +kernel
theorem block1078_5_23 : evaluate ⟨8,4,2⟩ ⟨6,3,1⟩ plan1078 5 23 = true := by decide +kernel
theorem block1078_5_24 : evaluate ⟨8,4,2⟩ ⟨6,3,1⟩ plan1078 5 24 = true := by decide +kernel
theorem block1078_5_25 : evaluate ⟨8,4,2⟩ ⟨6,3,1⟩ plan1078 5 25 = true := by decide +kernel

end Diffraction.Enumeration.Checks
