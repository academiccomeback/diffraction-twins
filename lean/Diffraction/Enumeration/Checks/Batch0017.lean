import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (11, 3, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block1108_0_0 : evaluate ⟨11,3,1⟩ ⟨4,1,1⟩ plan1108 0 0 = true := by decide +kernel
theorem block1319_0_0 : evaluate ⟨11,3,1⟩ ⟨8,3,1⟩ plan1319 0 0 = true := by decide +kernel
theorem block1326_0_0 : evaluate ⟨11,3,1⟩ ⟨5,1,1⟩ plan1326 0 0 = true := by decide +kernel
theorem block1603_0_0 : evaluate ⟨11,3,1⟩ ⟨7,3,1⟩ plan1603 0 0 = true := by decide +kernel
theorem block1611_0_0 : evaluate ⟨11,3,1⟩ ⟨6,1,1⟩ plan1611 0 0 = true := by decide +kernel
theorem block1666_0_0 : evaluate ⟨11,3,1⟩ ⟨3,2,1⟩ plan1666 0 0 = true := by decide +kernel
theorem block1667_0_0 : evaluate ⟨11,3,1⟩ ⟨4,2,1⟩ plan1667 0 0 = true := by decide +kernel
theorem block1668_0_0 : evaluate ⟨11,3,1⟩ ⟨5,2,1⟩ plan1668 0 0 = true := by decide +kernel
theorem block1669_0_0 : evaluate ⟨11,3,1⟩ ⟨6,2,1⟩ plan1669 0 0 = true := by decide +kernel
theorem block1670_0_0 : evaluate ⟨11,3,1⟩ ⟨7,2,1⟩ plan1670 0 0 = true := by decide +kernel
theorem block1671_0_0 : evaluate ⟨11,3,1⟩ ⟨8,2,1⟩ plan1671 0 0 = true := by decide +kernel
theorem block1672_0_0 : evaluate ⟨11,3,1⟩ ⟨9,2,1⟩ plan1672 0 0 = true := by decide +kernel
theorem block1673_0_0 : evaluate ⟨11,3,1⟩ ⟨10,2,1⟩ plan1673 0 0 = true := by decide +kernel
theorem block1852_0_0 : evaluate ⟨11,3,1⟩ ⟨6,3,1⟩ plan1852 0 0 = true := by decide +kernel
theorem block1863_0_0 : evaluate ⟨11,3,1⟩ ⟨7,1,1⟩ plan1863 0 0 = true := by decide +kernel
theorem block2059_0_0 : evaluate ⟨11,3,1⟩ ⟨5,3,1⟩ plan2059 0 0 = true := by decide +kernel
theorem block2065_0_0 : evaluate ⟨11,3,1⟩ ⟨8,1,1⟩ plan2065 0 0 = true := by decide +kernel
theorem block2247_0_0 : evaluate ⟨11,3,1⟩ ⟨4,3,1⟩ plan2247 0 0 = true := by decide +kernel
theorem block2259_0_0 : evaluate ⟨11,3,1⟩ ⟨9,1,1⟩ plan2259 0 0 = true := by decide +kernel
theorem block2401_0_0 : evaluate ⟨11,3,1⟩ ⟨3,3,1⟩ plan2401 0 0 = true := by decide +kernel
theorem block2403_0_0 : evaluate ⟨11,3,1⟩ ⟨10,1,1⟩ plan2403 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
