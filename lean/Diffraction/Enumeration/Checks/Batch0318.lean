import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (4, 6, 3). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0835_1_0 : evaluate ⟨4,6,3⟩ ⟨3,5,2⟩ plan0835 1 0 = true := by decide +kernel
theorem block0835_1_1 : evaluate ⟨4,6,3⟩ ⟨3,5,2⟩ plan0835 1 1 = true := by decide +kernel
theorem block1010_0_0 : evaluate ⟨4,6,3⟩ ⟨3,6,2⟩ plan1010 0 0 = true := by decide +kernel
theorem block1021_0_0 : evaluate ⟨4,6,3⟩ ⟨3,1,2⟩ plan1021 0 0 = true := by decide +kernel
theorem block1217_0_0 : evaluate ⟨4,6,3⟩ ⟨3,3,3⟩ plan1217 0 0 = true := by decide +kernel
theorem block1246_0_0 : evaluate ⟨4,6,3⟩ ⟨3,4,1⟩ plan1246 0 0 = true := by decide +kernel
theorem block1247_0_0 : evaluate ⟨4,6,3⟩ ⟨4,3,2⟩ plan1247 0 0 = true := by decide +kernel
theorem block1625_0_0 : evaluate ⟨4,6,3⟩ ⟨4,2,3⟩ plan1625 0 0 = true := by decide +kernel
theorem block1690_0_0 : evaluate ⟨4,6,3⟩ ⟨3,2,3⟩ plan1690 0 0 = true := by decide +kernel
theorem block1716_0_0 : evaluate ⟨4,6,3⟩ ⟨3,5,1⟩ plan1716 0 0 = true := by decide +kernel
theorem block1717_0_0 : evaluate ⟨4,6,3⟩ ⟨4,2,2⟩ plan1717 0 0 = true := by decide +kernel
theorem block1837_0_0 : evaluate ⟨4,6,3⟩ ⟨4,3,1⟩ plan1837 0 0 = true := by decide +kernel
theorem block1838_0_0 : evaluate ⟨4,6,3⟩ ⟨4,4,1⟩ plan1838 0 0 = true := by decide +kernel
theorem block1856_0_0 : evaluate ⟨4,6,3⟩ ⟨4,2,1⟩ plan1856 0 0 = true := by decide +kernel
theorem block1857_0_0 : evaluate ⟨4,6,3⟩ ⟨4,5,1⟩ plan1857 0 0 = true := by decide +kernel
theorem block1887_0_0 : evaluate ⟨4,6,3⟩ ⟨4,1,1⟩ plan1887 0 0 = true := by decide +kernel
theorem block2203_0_0 : evaluate ⟨4,6,3⟩ ⟨3,6,1⟩ plan2203 0 0 = true := by decide +kernel
theorem block2214_0_0 : evaluate ⟨4,6,3⟩ ⟨3,1,3⟩ plan2214 0 0 = true := by decide +kernel
theorem block2215_0_0 : evaluate ⟨4,6,3⟩ ⟨4,1,2⟩ plan2215 0 0 = true := by decide +kernel
theorem block2424_0_0 : evaluate ⟨4,6,3⟩ ⟨4,1,3⟩ plan2424 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
