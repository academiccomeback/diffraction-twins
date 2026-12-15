import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (13, 3, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0446_0_0 : evaluate ⟨13,3,1⟩ ⟨4,1,1⟩ plan0446 0 0 = true := by decide +kernel
theorem block0598_0_0 : evaluate ⟨13,3,1⟩ ⟨10,3,1⟩ plan0598 0 0 = true := by decide +kernel
theorem block0605_0_0 : evaluate ⟨13,3,1⟩ ⟨5,1,1⟩ plan0605 0 0 = true := by decide +kernel
theorem block0809_0_0 : evaluate ⟨13,3,1⟩ ⟨9,3,1⟩ plan0809 0 0 = true := by decide +kernel
theorem block0812_0_0 : evaluate ⟨13,3,1⟩ ⟨6,1,1⟩ plan0812 0 0 = true := by decide +kernel
theorem block1095_0_0 : evaluate ⟨13,3,1⟩ ⟨8,3,1⟩ plan1095 0 0 = true := by decide +kernel
theorem block1102_0_0 : evaluate ⟨13,3,1⟩ ⟨7,1,1⟩ plan1102 0 0 = true := by decide +kernel
theorem block1166_0_0 : evaluate ⟨13,3,1⟩ ⟨3,2,1⟩ plan1166 0 0 = true := by decide +kernel
theorem block1167_0_0 : evaluate ⟨13,3,1⟩ ⟨4,2,1⟩ plan1167 0 0 = true := by decide +kernel
theorem block1168_0_0 : evaluate ⟨13,3,1⟩ ⟨5,2,1⟩ plan1168 0 0 = true := by decide +kernel
theorem block1169_0_0 : evaluate ⟨13,3,1⟩ ⟨6,2,1⟩ plan1169 0 0 = true := by decide +kernel
theorem block1170_0_0 : evaluate ⟨13,3,1⟩ ⟨7,2,1⟩ plan1170 0 0 = true := by decide +kernel
theorem block1171_0_0 : evaluate ⟨13,3,1⟩ ⟨8,2,1⟩ plan1171 0 0 = true := by decide +kernel
theorem block1172_0_0 : evaluate ⟨13,3,1⟩ ⟨9,2,1⟩ plan1172 0 0 = true := by decide +kernel
theorem block1173_0_0 : evaluate ⟨13,3,1⟩ ⟨10,2,1⟩ plan1173 0 0 = true := by decide +kernel
theorem block1174_0_0 : evaluate ⟨13,3,1⟩ ⟨11,2,1⟩ plan1174 0 0 = true := by decide +kernel
theorem block1175_0_0 : evaluate ⟨13,3,1⟩ ⟨12,2,1⟩ plan1175 0 0 = true := by decide +kernel
theorem block1312_0_0 : evaluate ⟨13,3,1⟩ ⟨7,3,1⟩ plan1312 0 0 = true := by decide +kernel
theorem block1316_0_0 : evaluate ⟨13,3,1⟩ ⟨8,1,1⟩ plan1316 0 0 = true := by decide +kernel
theorem block1595_0_0 : evaluate ⟨13,3,1⟩ ⟨6,3,1⟩ plan1595 0 0 = true := by decide +kernel
theorem block1600_0_0 : evaluate ⟨13,3,1⟩ ⟨9,1,1⟩ plan1600 0 0 = true := by decide +kernel
theorem block1835_0_0 : evaluate ⟨13,3,1⟩ ⟨5,3,1⟩ plan1835 0 0 = true := by decide +kernel
theorem block1846_0_0 : evaluate ⟨13,3,1⟩ ⟨10,1,1⟩ plan1846 0 0 = true := by decide +kernel
theorem block2051_0_0 : evaluate ⟨13,3,1⟩ ⟨4,3,1⟩ plan2051 0 0 = true := by decide +kernel
theorem block2057_0_0 : evaluate ⟨13,3,1⟩ ⟨11,1,1⟩ plan2057 0 0 = true := by decide +kernel
theorem block2241_0_0 : evaluate ⟨13,3,1⟩ ⟨3,3,1⟩ plan2241 0 0 = true := by decide +kernel
theorem block2244_0_0 : evaluate ⟨13,3,1⟩ ⟨12,1,1⟩ plan2244 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
