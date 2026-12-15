import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (18, 3, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0029_0_0 : evaluate ⟨18,3,1⟩ ⟨4,1,1⟩ plan0029 0 0 = true := by decide +kernel
theorem block0040_0_0 : evaluate ⟨18,3,1⟩ ⟨15,3,1⟩ plan0040 0 0 = true := by decide +kernel
theorem block0041_0_0 : evaluate ⟨18,3,1⟩ ⟨5,1,1⟩ plan0041 0 0 = true := by decide +kernel
theorem block0058_0_0 : evaluate ⟨18,3,1⟩ ⟨14,3,1⟩ plan0058 0 0 = true := by decide +kernel
theorem block0060_0_0 : evaluate ⟨18,3,1⟩ ⟨6,1,1⟩ plan0060 0 0 = true := by decide +kernel
theorem block0080_0_0 : evaluate ⟨18,3,1⟩ ⟨13,3,1⟩ plan0080 0 0 = true := by decide +kernel
theorem block0082_0_0 : evaluate ⟨18,3,1⟩ ⟨7,1,1⟩ plan0082 0 0 = true := by decide +kernel
theorem block0107_0_0 : evaluate ⟨18,3,1⟩ ⟨12,3,1⟩ plan0107 0 0 = true := by decide +kernel
theorem block0110_0_0 : evaluate ⟨18,3,1⟩ ⟨8,1,1⟩ plan0110 0 0 = true := by decide +kernel
theorem block0157_0_0 : evaluate ⟨18,3,1⟩ ⟨11,3,1⟩ plan0157 0 0 = true := by decide +kernel
theorem block0159_0_0 : evaluate ⟨18,3,1⟩ ⟨9,1,1⟩ plan0159 0 0 = true := by decide +kernel
theorem block0192_0_0 : evaluate ⟨18,3,1⟩ ⟨3,2,1⟩ plan0192 0 0 = true := by decide +kernel
theorem block0193_0_0 : evaluate ⟨18,3,1⟩ ⟨4,2,1⟩ plan0193 0 0 = true := by decide +kernel
theorem block0194_0_0 : evaluate ⟨18,3,1⟩ ⟨5,2,1⟩ plan0194 0 0 = true := by decide +kernel
theorem block0195_0_0 : evaluate ⟨18,3,1⟩ ⟨6,2,1⟩ plan0195 0 0 = true := by decide +kernel
theorem block0196_0_0 : evaluate ⟨18,3,1⟩ ⟨7,2,1⟩ plan0196 0 0 = true := by decide +kernel
theorem block0197_0_0 : evaluate ⟨18,3,1⟩ ⟨8,2,1⟩ plan0197 0 0 = true := by decide +kernel
theorem block0198_0_0 : evaluate ⟨18,3,1⟩ ⟨9,2,1⟩ plan0198 0 0 = true := by decide +kernel
theorem block0199_0_0 : evaluate ⟨18,3,1⟩ ⟨10,2,1⟩ plan0199 0 0 = true := by decide +kernel
theorem block0200_0_0 : evaluate ⟨18,3,1⟩ ⟨11,2,1⟩ plan0200 0 0 = true := by decide +kernel
theorem block0201_0_0 : evaluate ⟨18,3,1⟩ ⟨12,2,1⟩ plan0201 0 0 = true := by decide +kernel
theorem block0202_0_0 : evaluate ⟨18,3,1⟩ ⟨13,2,1⟩ plan0202 0 0 = true := by decide +kernel
theorem block0203_0_0 : evaluate ⟨18,3,1⟩ ⟨14,2,1⟩ plan0203 0 0 = true := by decide +kernel
theorem block0204_0_0 : evaluate ⟨18,3,1⟩ ⟨15,2,1⟩ plan0204 0 0 = true := by decide +kernel
theorem block0205_0_0 : evaluate ⟨18,3,1⟩ ⟨16,2,1⟩ plan0205 0 0 = true := by decide +kernel
theorem block0206_0_0 : evaluate ⟨18,3,1⟩ ⟨17,2,1⟩ plan0206 0 0 = true := by decide +kernel
theorem block0256_0_0 : evaluate ⟨18,3,1⟩ ⟨10,3,1⟩ plan0256 0 0 = true := by decide +kernel
theorem block0260_0_0 : evaluate ⟨18,3,1⟩ ⟨10,1,1⟩ plan0260 0 0 = true := by decide +kernel
theorem block0375_0_0 : evaluate ⟨18,3,1⟩ ⟨9,3,1⟩ plan0375 0 0 = true := by decide +kernel
theorem block0376_0_0 : evaluate ⟨18,3,1⟩ ⟨11,1,1⟩ plan0376 0 0 = true := by decide +kernel
theorem block0536_0_0 : evaluate ⟨18,3,1⟩ ⟨8,3,1⟩ plan0536 0 0 = true := by decide +kernel
theorem block0544_0_0 : evaluate ⟨18,3,1⟩ ⟨12,1,1⟩ plan0544 0 0 = true := by decide +kernel
theorem block0718_0_0 : evaluate ⟨18,3,1⟩ ⟨7,3,1⟩ plan0718 0 0 = true := by decide +kernel
theorem block0734_0_0 : evaluate ⟨18,3,1⟩ ⟨13,1,1⟩ plan0734 0 0 = true := by decide +kernel
theorem block0949_0_0 : evaluate ⟨18,3,1⟩ ⟨6,3,1⟩ plan0949 0 0 = true := by decide +kernel
theorem block0961_0_0 : evaluate ⟨18,3,1⟩ ⟨14,1,1⟩ plan0961 0 0 = true := by decide +kernel
theorem block1203_0_0 : evaluate ⟨18,3,1⟩ ⟨5,3,1⟩ plan1203 0 0 = true := by decide +kernel
theorem block1216_0_0 : evaluate ⟨18,3,1⟩ ⟨15,1,1⟩ plan1216 0 0 = true := by decide +kernel
theorem block1433_0_0 : evaluate ⟨18,3,1⟩ ⟨4,3,1⟩ plan1433 0 0 = true := by decide +kernel
theorem block1454_0_0 : evaluate ⟨18,3,1⟩ ⟨16,1,1⟩ plan1454 0 0 = true := by decide +kernel
theorem block1678_0_0 : evaluate ⟨18,3,1⟩ ⟨3,3,1⟩ plan1678 0 0 = true := by decide +kernel
theorem block1685_0_0 : evaluate ⟨18,3,1⟩ ⟨17,1,1⟩ plan1685 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
