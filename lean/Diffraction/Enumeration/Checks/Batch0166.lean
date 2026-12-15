import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (13, 2, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0070_0_0 : evaluate ⟨13,2,2⟩ ⟨4,1,1⟩ plan0070 0 0 = true := by decide +kernel
theorem block0118_0_0 : evaluate ⟨13,2,2⟩ ⟨10,2,2⟩ plan0118 0 0 = true := by decide +kernel
theorem block0120_0_0 : evaluate ⟨13,2,2⟩ ⟨5,1,1⟩ plan0120 0 0 = true := by decide +kernel
theorem block0174_0_0 : evaluate ⟨13,2,2⟩ ⟨9,2,2⟩ plan0174 0 0 = true := by decide +kernel
theorem block0177_0_0 : evaluate ⟨13,2,2⟩ ⟨6,1,1⟩ plan0177 0 0 = true := by decide +kernel
theorem block0391_0_0 : evaluate ⟨13,2,2⟩ ⟨8,2,2⟩ plan0391 0 0 = true := by decide +kernel
theorem block0394_0_0 : evaluate ⟨13,2,2⟩ ⟨7,1,1⟩ plan0394 0 0 = true := by decide +kernel
theorem block0597_0_0 : evaluate ⟨13,2,2⟩ ⟨7,2,2⟩ plan0597 0 0 = true := by decide +kernel
theorem block0604_0_0 : evaluate ⟨13,2,2⟩ ⟨8,1,1⟩ plan0604 0 0 = true := by decide +kernel
theorem block0986_0_0 : evaluate ⟨13,2,2⟩ ⟨6,2,2⟩ plan0986 0 0 = true := by decide +kernel
theorem block0994_0_0 : evaluate ⟨13,2,2⟩ ⟨9,1,1⟩ plan0994 0 0 = true := by decide +kernel
theorem block1196_0_0 : evaluate ⟨13,2,2⟩ ⟨8,1,2⟩ plan1196 0 0 = true := by decide +kernel
theorem block1197_0_0 : evaluate ⟨13,2,2⟩ ⟨8,2,1⟩ plan1197 0 0 = true := by decide +kernel
theorem block1199_0_0 : evaluate ⟨13,2,2⟩ ⟨7,1,2⟩ plan1199 0 0 = true := by decide +kernel
theorem block1200_0_0 : evaluate ⟨13,2,2⟩ ⟨7,2,1⟩ plan1200 0 0 = true := by decide +kernel
theorem block1201_0_0 : evaluate ⟨13,2,2⟩ ⟨9,1,2⟩ plan1201 0 0 = true := by decide +kernel
theorem block1202_0_0 : evaluate ⟨13,2,2⟩ ⟨9,2,1⟩ plan1202 0 0 = true := by decide +kernel
theorem block1211_0_0 : evaluate ⟨13,2,2⟩ ⟨6,1,2⟩ plan1211 0 0 = true := by decide +kernel
theorem block1212_0_0 : evaluate ⟨13,2,2⟩ ⟨6,2,1⟩ plan1212 0 0 = true := by decide +kernel
theorem block1213_0_0 : evaluate ⟨13,2,2⟩ ⟨10,1,2⟩ plan1213 0 0 = true := by decide +kernel
theorem block1214_0_0 : evaluate ⟨13,2,2⟩ ⟨10,2,1⟩ plan1214 0 0 = true := by decide +kernel
theorem block1222_0_0 : evaluate ⟨13,2,2⟩ ⟨5,1,2⟩ plan1222 0 0 = true := by decide +kernel
theorem block1223_0_0 : evaluate ⟨13,2,2⟩ ⟨5,2,1⟩ plan1223 0 0 = true := by decide +kernel
theorem block1224_0_0 : evaluate ⟨13,2,2⟩ ⟨11,1,2⟩ plan1224 0 0 = true := by decide +kernel
theorem block1225_0_0 : evaluate ⟨13,2,2⟩ ⟨11,2,1⟩ plan1225 0 0 = true := by decide +kernel
theorem block1235_0_0 : evaluate ⟨13,2,2⟩ ⟨4,1,2⟩ plan1235 0 0 = true := by decide +kernel
theorem block1236_0_0 : evaluate ⟨13,2,2⟩ ⟨4,2,1⟩ plan1236 0 0 = true := by decide +kernel
theorem block1237_0_0 : evaluate ⟨13,2,2⟩ ⟨12,1,2⟩ plan1237 0 0 = true := by decide +kernel
theorem block1238_0_0 : evaluate ⟨13,2,2⟩ ⟨12,2,1⟩ plan1238 0 0 = true := by decide +kernel
theorem block1242_0_0 : evaluate ⟨13,2,2⟩ ⟨3,1,2⟩ plan1242 0 0 = true := by decide +kernel
theorem block1243_0_0 : evaluate ⟨13,2,2⟩ ⟨3,2,1⟩ plan1243 0 0 = true := by decide +kernel
theorem block1311_0_0 : evaluate ⟨13,2,2⟩ ⟨5,2,2⟩ plan1311 0 0 = true := by decide +kernel
theorem block1315_0_0 : evaluate ⟨13,2,2⟩ ⟨10,1,1⟩ plan1315 0 0 = true := by decide +kernel
theorem block1733_0_0 : evaluate ⟨13,2,2⟩ ⟨4,2,2⟩ plan1733 0 0 = true := by decide +kernel
theorem block1744_0_0 : evaluate ⟨13,2,2⟩ ⟨11,1,1⟩ plan1744 0 0 = true := by decide +kernel
theorem block2050_0_0 : evaluate ⟨13,2,2⟩ ⟨3,2,2⟩ plan2050 0 0 = true := by decide +kernel
theorem block2056_0_0 : evaluate ⟨13,2,2⟩ ⟨12,1,1⟩ plan2056 0 0 = true := by decide +kernel
theorem block2394_0_0 : evaluate ⟨13,2,2⟩ ⟨13,1,1⟩ plan2394 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
