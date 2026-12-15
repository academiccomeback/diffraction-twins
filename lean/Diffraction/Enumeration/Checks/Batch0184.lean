import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (10, 3, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0935_3_4 : evaluate ⟨10,3,2⟩ ⟨7,2,1⟩ plan0935 3 4 = true := by decide +kernel
theorem block0935_3_5 : evaluate ⟨10,3,2⟩ ⟨7,2,1⟩ plan0935 3 5 = true := by decide +kernel
theorem block0935_3_6 : evaluate ⟨10,3,2⟩ ⟨7,2,1⟩ plan0935 3 6 = true := by decide +kernel
theorem block0935_3_7 : evaluate ⟨10,3,2⟩ ⟨7,2,1⟩ plan0935 3 7 = true := by decide +kernel
theorem block0992_0_0 : evaluate ⟨10,3,2⟩ ⟨9,3,1⟩ plan0992 0 0 = true := by decide +kernel
theorem block1003_0_0 : evaluate ⟨10,3,2⟩ ⟨3,1,2⟩ plan1003 0 0 = true := by decide +kernel
theorem block1094_0_0 : evaluate ⟨10,3,2⟩ ⟨8,3,1⟩ plan1094 0 0 = true := by decide +kernel
theorem block1098_0_0 : evaluate ⟨10,3,2⟩ ⟨4,1,2⟩ plan1098 0 0 = true := by decide +kernel
theorem block1185_0_0 : evaluate ⟨10,3,2⟩ ⟨4,2,2⟩ plan1185 0 0 = true := by decide +kernel
theorem block1195_2_0 : evaluate ⟨10,3,2⟩ ⟨8,2,1⟩ plan1195 2 0 = true := by decide +kernel
theorem block1195_2_1 : evaluate ⟨10,3,2⟩ ⟨8,2,1⟩ plan1195 2 1 = true := by decide +kernel
theorem block1195_3_4 : evaluate ⟨10,3,2⟩ ⟨8,2,1⟩ plan1195 3 4 = true := by decide +kernel
theorem block1195_3_5 : evaluate ⟨10,3,2⟩ ⟨8,2,1⟩ plan1195 3 5 = true := by decide +kernel
theorem block1195_3_6 : evaluate ⟨10,3,2⟩ ⟨8,2,1⟩ plan1195 3 6 = true := by decide +kernel
theorem block1195_3_7 : evaluate ⟨10,3,2⟩ ⟨8,2,1⟩ plan1195 3 7 = true := by decide +kernel
theorem block1241_0_0 : evaluate ⟨10,3,2⟩ ⟨7,3,1⟩ plan1241 0 0 = true := by decide +kernel
theorem block1254_0_0 : evaluate ⟨10,3,2⟩ ⟨5,1,2⟩ plan1254 0 0 = true := by decide +kernel
theorem block1305_0_0 : evaluate ⟨10,3,2⟩ ⟨6,3,1⟩ plan1305 0 0 = true := by decide +kernel
theorem block1309_0_0 : evaluate ⟨10,3,2⟩ ⟨6,1,2⟩ plan1309 0 0 = true := by decide +kernel
theorem block1324_0_0 : evaluate ⟨10,3,2⟩ ⟨4,3,2⟩ plan1324 0 0 = true := by decide +kernel
theorem block1331_0_0 : evaluate ⟨10,3,2⟩ ⟨8,1,1⟩ plan1331 0 0 = true := by decide +kernel
theorem block1417_1_0 : evaluate ⟨10,3,2⟩ ⟨3,2,2⟩ plan1417 1 0 = true := by decide +kernel
theorem block1417_1_1 : evaluate ⟨10,3,2⟩ ⟨3,2,2⟩ plan1417 1 1 = true := by decide +kernel
theorem block1430_1_0 : evaluate ⟨10,3,2⟩ ⟨9,2,1⟩ plan1430 1 0 = true := by decide +kernel
theorem block1430_2_2 : evaluate ⟨10,3,2⟩ ⟨9,2,1⟩ plan1430 2 2 = true := by decide +kernel

end Diffraction.Enumeration.Checks
