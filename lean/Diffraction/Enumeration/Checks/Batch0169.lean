import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (4, 7, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0914_0_0 : evaluate ⟨4,7,2⟩ ⟨3,6,2⟩ plan0914 0 0 = true := by decide +kernel
theorem block0970_0_0 : evaluate ⟨4,7,2⟩ ⟨3,2,1⟩ plan0970 0 0 = true := by decide +kernel
theorem block1022_0_0 : evaluate ⟨4,7,2⟩ ⟨4,4,2⟩ plan1022 0 0 = true := by decide +kernel
theorem block1187_0_0 : evaluate ⟨4,7,2⟩ ⟨3,5,2⟩ plan1187 0 0 = true := by decide +kernel
theorem block1228_0_0 : evaluate ⟨4,7,2⟩ ⟨3,3,1⟩ plan1228 0 0 = true := by decide +kernel
theorem block1422_0_0 : evaluate ⟨4,7,2⟩ ⟨3,4,2⟩ plan1422 0 0 = true := by decide +kernel
theorem block1461_0_0 : evaluate ⟨4,7,2⟩ ⟨3,4,1⟩ plan1461 0 0 = true := by decide +kernel
theorem block1618_0_0 : evaluate ⟨4,7,2⟩ ⟨4,3,2⟩ plan1618 0 0 = true := by decide +kernel
theorem block1676_0_0 : evaluate ⟨4,7,2⟩ ⟨3,3,2⟩ plan1676 0 0 = true := by decide +kernel
theorem block1691_0_0 : evaluate ⟨4,7,2⟩ ⟨3,5,1⟩ plan1691 0 0 = true := by decide +kernel
theorem block1765_0_0 : evaluate ⟨4,7,2⟩ ⟨4,6,1⟩ plan1765 0 0 = true := by decide +kernel
theorem block1858_0_0 : evaluate ⟨4,7,2⟩ ⟨4,5,1⟩ plan1858 0 0 = true := by decide +kernel
theorem block1927_0_0 : evaluate ⟨4,7,2⟩ ⟨3,2,2⟩ plan1927 0 0 = true := by decide +kernel
theorem block1935_0_0 : evaluate ⟨4,7,2⟩ ⟨3,6,1⟩ plan1935 0 0 = true := by decide +kernel
theorem block1980_0_0 : evaluate ⟨4,7,2⟩ ⟨4,4,1⟩ plan1980 0 0 = true := by decide +kernel
theorem block2053_0_0 : evaluate ⟨4,7,2⟩ ⟨4,3,1⟩ plan2053 0 0 = true := by decide +kernel
theorem block2152_0_0 : evaluate ⟨4,7,2⟩ ⟨4,2,1⟩ plan2152 0 0 = true := by decide +kernel
theorem block2216_0_0 : evaluate ⟨4,7,2⟩ ⟨4,2,2⟩ plan2216 0 0 = true := by decide +kernel
theorem block2225_0_0 : evaluate ⟨4,7,2⟩ ⟨3,7,1⟩ plan2225 0 0 = true := by decide +kernel
theorem block2227_0_0 : evaluate ⟨4,7,2⟩ ⟨3,1,2⟩ plan2227 0 0 = true := by decide +kernel
theorem block2284_0_0 : evaluate ⟨4,7,2⟩ ⟨4,1,1⟩ plan2284 0 0 = true := by decide +kernel
theorem block2522_0_0 : evaluate ⟨4,7,2⟩ ⟨4,1,2⟩ plan2522 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
