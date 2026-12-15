import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (9, 4, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block1111_0_0 : evaluate ⟨9,4,1⟩ ⟨4,1,1⟩ plan1111 0 0 = true := by decide +kernel
theorem block1290_0_0 : evaluate ⟨9,4,1⟩ ⟨3,2,1⟩ plan1290 0 0 = true := by decide +kernel
theorem block1291_0_0 : evaluate ⟨9,4,1⟩ ⟨8,3,1⟩ plan1291 0 0 = true := by decide +kernel
theorem block1394_0_0 : evaluate ⟨9,4,1⟩ ⟨4,2,1⟩ plan1394 0 0 = true := by decide +kernel
theorem block1395_0_0 : evaluate ⟨9,4,1⟩ ⟨7,3,1⟩ plan1395 0 0 = true := by decide +kernel
theorem block1539_0_0 : evaluate ⟨9,4,1⟩ ⟨6,4,1⟩ plan1539 0 0 = true := by decide +kernel
theorem block1553_0_0 : evaluate ⟨9,4,1⟩ ⟨5,1,1⟩ plan1553 0 0 = true := by decide +kernel
theorem block1576_0_0 : evaluate ⟨9,4,1⟩ ⟨5,2,1⟩ plan1576 0 0 = true := by decide +kernel
theorem block1577_0_0 : evaluate ⟨9,4,1⟩ ⟨6,3,1⟩ plan1577 0 0 = true := by decide +kernel
theorem block1660_0_0 : evaluate ⟨9,4,1⟩ ⟨5,3,1⟩ plan1660 0 0 = true := by decide +kernel
theorem block1661_0_0 : evaluate ⟨9,4,1⟩ ⟨6,2,1⟩ plan1661 0 0 = true := by decide +kernel
theorem block1817_0_0 : evaluate ⟨9,4,1⟩ ⟨4,3,1⟩ plan1817 0 0 = true := by decide +kernel
theorem block1818_0_0 : evaluate ⟨9,4,1⟩ ⟨7,2,1⟩ plan1818 0 0 = true := by decide +kernel
theorem block1867_0_0 : evaluate ⟨9,4,1⟩ ⟨5,4,1⟩ plan1867 0 0 = true := by decide +kernel
theorem block1876_0_0 : evaluate ⟨9,4,1⟩ ⟨6,1,1⟩ plan1876 0 0 = true := by decide +kernel
theorem block1918_0_0 : evaluate ⟨9,4,1⟩ ⟨3,3,1⟩ plan1918 0 0 = true := by decide +kernel
theorem block1919_0_0 : evaluate ⟨9,4,1⟩ ⟨8,2,1⟩ plan1919 0 0 = true := by decide +kernel
theorem block2198_0_0 : evaluate ⟨9,4,1⟩ ⟨4,4,1⟩ plan2198 0 0 = true := by decide +kernel
theorem block2213_0_0 : evaluate ⟨9,4,1⟩ ⟨7,1,1⟩ plan2213 0 0 = true := by decide +kernel
theorem block2409_0_0 : evaluate ⟨9,4,1⟩ ⟨3,4,1⟩ plan2409 0 0 = true := by decide +kernel
theorem block2420_0_0 : evaluate ⟨9,4,1⟩ ⟨8,1,1⟩ plan2420 0 0 = true := by decide +kernel
theorem block2587_0_0 : evaluate ⟨9,4,1⟩ ⟨9,1,1⟩ plan2587 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
