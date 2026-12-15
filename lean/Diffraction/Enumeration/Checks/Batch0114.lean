import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (9, 6, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0643_6_58 : evaluate ⟨9,6,1⟩ ⟨6,2,1⟩ plan0643 6 58 = true := by decide +kernel
theorem block0643_6_59 : evaluate ⟨9,6,1⟩ ⟨6,2,1⟩ plan0643 6 59 = true := by decide +kernel
theorem block0643_5_30 : evaluate ⟨9,6,1⟩ ⟨6,2,1⟩ plan0643 5 30 = true := by decide +kernel
theorem block0643_6_62 : evaluate ⟨9,6,1⟩ ⟨6,2,1⟩ plan0643 6 62 = true := by decide +kernel
theorem block0643_6_63 : evaluate ⟨9,6,1⟩ ⟨6,2,1⟩ plan0643 6 63 = true := by decide +kernel
theorem block0644_1_0 : evaluate ⟨9,6,1⟩ ⟨7,3,1⟩ plan0644 1 0 = true := by decide +kernel
theorem block0644_1_1 : evaluate ⟨9,6,1⟩ ⟨7,3,1⟩ plan0644 1 1 = true := by decide +kernel
theorem block0784_0_0 : evaluate ⟨9,6,1⟩ ⟨3,4,1⟩ plan0784 0 0 = true := by decide +kernel
theorem block0785_0_0 : evaluate ⟨9,6,1⟩ ⟨8,3,1⟩ plan0785 0 0 = true := by decide +kernel
theorem block0821_0_0 : evaluate ⟨9,6,1⟩ ⟨5,6,1⟩ plan0821 0 0 = true := by decide +kernel
theorem block0829_0_0 : evaluate ⟨9,6,1⟩ ⟨6,1,1⟩ plan0829 0 0 = true := by decide +kernel
theorem block1036_0_0 : evaluate ⟨9,6,1⟩ ⟨9,3,1⟩ plan1036 0 0 = true := by decide +kernel
theorem block1062_1_0 : evaluate ⟨9,6,1⟩ ⟨4,5,1⟩ plan1062 1 0 = true := by decide +kernel
theorem block1062_1_1 : evaluate ⟨9,6,1⟩ ⟨4,5,1⟩ plan1062 1 1 = true := by decide +kernel
theorem block1063_0_0 : evaluate ⟨9,6,1⟩ ⟨7,2,1⟩ plan1063 0 0 = true := by decide +kernel
theorem block1398_0_0 : evaluate ⟨9,6,1⟩ ⟨3,5,1⟩ plan1398 0 0 = true := by decide +kernel
theorem block1399_0_0 : evaluate ⟨9,6,1⟩ ⟨8,2,1⟩ plan1399 0 0 = true := by decide +kernel
theorem block1540_0_0 : evaluate ⟨9,6,1⟩ ⟨4,6,1⟩ plan1540 0 0 = true := by decide +kernel
theorem block1554_0_0 : evaluate ⟨9,6,1⟩ ⟨7,1,1⟩ plan1554 0 0 = true := by decide +kernel
theorem block1881_0_0 : evaluate ⟨9,6,1⟩ ⟨9,2,1⟩ plan1881 0 0 = true := by decide +kernel
theorem block2071_0_0 : evaluate ⟨9,6,1⟩ ⟨3,6,1⟩ plan2071 0 0 = true := by decide +kernel
theorem block2080_0_0 : evaluate ⟨9,6,1⟩ ⟨8,1,1⟩ plan2080 0 0 = true := by decide +kernel
theorem block2496_0_0 : evaluate ⟨9,6,1⟩ ⟨9,1,1⟩ plan2496 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
