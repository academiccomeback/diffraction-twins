import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (6, 6, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block1339_0_0 : evaluate ⟨6,6,2⟩ ⟨6,2,2⟩ plan1339 0 0 = true := by decide +kernel
theorem block1535_0_0 : evaluate ⟨6,6,2⟩ ⟨4,6,1⟩ plan1535 0 0 = true := by decide +kernel
theorem block1546_0_0 : evaluate ⟨6,6,2⟩ ⟨4,1,2⟩ plan1546 0 0 = true := by decide +kernel
theorem block1608_0_0 : evaluate ⟨6,6,2⟩ ⟨6,3,1⟩ plan1608 0 0 = true := by decide +kernel
theorem block1986_0_0 : evaluate ⟨6,6,2⟩ ⟨6,2,1⟩ plan1986 0 0 = true := by decide +kernel
theorem block1997_0_0 : evaluate ⟨6,6,2⟩ ⟨3,6,1⟩ plan1997 0 0 = true := by decide +kernel
theorem block2006_0_0 : evaluate ⟨6,6,2⟩ ⟨5,1,2⟩ plan2006 0 0 = true := by decide +kernel
theorem block2280_0_0 : evaluate ⟨6,6,2⟩ ⟨6,1,1⟩ plan2280 0 0 = true := by decide +kernel
theorem block2377_0_0 : evaluate ⟨6,6,2⟩ ⟨6,1,2⟩ plan2377 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
