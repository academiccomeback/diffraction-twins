import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (7, 6, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0778_0_0 : evaluate ⟨7,6,1⟩ ⟨3,2,1⟩ plan0778 0 0 = true := by decide +kernel
theorem block0779_0_0 : evaluate ⟨7,6,1⟩ ⟨6,5,1⟩ plan0779 0 0 = true := by decide +kernel
theorem block1113_0_0 : evaluate ⟨7,6,1⟩ ⟨4,1,1⟩ plan1113 0 0 = true := by decide +kernel
theorem block1144_0_0 : evaluate ⟨7,6,1⟩ ⟨3,3,1⟩ plan1144 0 0 = true := by decide +kernel
theorem block1145_0_0 : evaluate ⟨7,6,1⟩ ⟨4,2,1⟩ plan1145 0 0 = true := by decide +kernel
theorem block1146_0_0 : evaluate ⟨7,6,1⟩ ⟨5,5,1⟩ plan1146 0 0 = true := by decide +kernel
theorem block1147_0_0 : evaluate ⟨7,6,1⟩ ⟨6,4,1⟩ plan1147 0 0 = true := by decide +kernel
theorem block1284_1_0 : evaluate ⟨7,6,1⟩ ⟨4,3,1⟩ plan1284 1 0 = true := by decide +kernel
theorem block1284_2_2 : evaluate ⟨7,6,1⟩ ⟨4,3,1⟩ plan1284 2 2 = true := by decide +kernel
theorem block1284_2_3 : evaluate ⟨7,6,1⟩ ⟨4,3,1⟩ plan1284 2 3 = true := by decide +kernel
theorem block1285_0_0 : evaluate ⟨7,6,1⟩ ⟨5,4,1⟩ plan1285 0 0 = true := by decide +kernel
theorem block1385_0_0 : evaluate ⟨7,6,1⟩ ⟨4,4,1⟩ plan1385 0 0 = true := by decide +kernel
theorem block1386_0_0 : evaluate ⟨7,6,1⟩ ⟨5,3,1⟩ plan1386 0 0 = true := by decide +kernel
theorem block1572_0_0 : evaluate ⟨7,6,1⟩ ⟨3,4,1⟩ plan1572 0 0 = true := by decide +kernel
theorem block1573_0_0 : evaluate ⟨7,6,1⟩ ⟨4,5,1⟩ plan1573 0 0 = true := by decide +kernel
theorem block1574_0_0 : evaluate ⟨7,6,1⟩ ⟨5,2,1⟩ plan1574 0 0 = true := by decide +kernel
theorem block1575_0_0 : evaluate ⟨7,6,1⟩ ⟨6,3,1⟩ plan1575 0 0 = true := by decide +kernel
theorem block1785_0_0 : evaluate ⟨7,6,1⟩ ⟨4,6,1⟩ plan1785 0 0 = true := by decide +kernel
theorem block1795_0_0 : evaluate ⟨7,6,1⟩ ⟨5,1,1⟩ plan1795 0 0 = true := by decide +kernel
theorem block1796_0_0 : evaluate ⟨7,6,1⟩ ⟨7,3,1⟩ plan1796 0 0 = true := by decide +kernel
theorem block1912_0_0 : evaluate ⟨7,6,1⟩ ⟨3,5,1⟩ plan1912 0 0 = true := by decide +kernel
theorem block1913_0_0 : evaluate ⟨7,6,1⟩ ⟨6,2,1⟩ plan1913 0 0 = true := by decide +kernel
theorem block2271_0_0 : evaluate ⟨7,6,1⟩ ⟨3,6,1⟩ plan2271 0 0 = true := by decide +kernel
theorem block2276_0_0 : evaluate ⟨7,6,1⟩ ⟨6,1,1⟩ plan2276 0 0 = true := by decide +kernel
theorem block2277_0_0 : evaluate ⟨7,6,1⟩ ⟨7,2,1⟩ plan2277 0 0 = true := by decide +kernel
theorem block2574_0_0 : evaluate ⟨7,6,1⟩ ⟨7,1,1⟩ plan2574 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
