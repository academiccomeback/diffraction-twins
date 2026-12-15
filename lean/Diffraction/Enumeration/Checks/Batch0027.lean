import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (8, 5, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0869_0_0 : evaluate ⟨8,5,1⟩ ⟨3,2,1⟩ plan0869 0 0 = true := by decide +kernel
theorem block0870_0_0 : evaluate ⟨8,5,1⟩ ⟨7,4,1⟩ plan0870 0 0 = true := by decide +kernel
theorem block1029_0_0 : evaluate ⟨8,5,1⟩ ⟨4,1,1⟩ plan1029 0 0 = true := by decide +kernel
theorem block1150_0_0 : evaluate ⟨8,5,1⟩ ⟨4,2,1⟩ plan1150 0 0 = true := by decide +kernel
theorem block1151_0_0 : evaluate ⟨8,5,1⟩ ⟨6,4,1⟩ plan1151 0 0 = true := by decide +kernel
theorem block1387_0_0 : evaluate ⟨8,5,1⟩ ⟨3,3,1⟩ plan1387 0 0 = true := by decide +kernel
theorem block1388_0_0 : evaluate ⟨8,5,1⟩ ⟨4,3,1⟩ plan1388 0 0 = true := by decide +kernel
theorem block1389_0_0 : evaluate ⟨8,5,1⟩ ⟨5,2,1⟩ plan1389 0 0 = true := by decide +kernel
theorem block1390_0_0 : evaluate ⟨8,5,1⟩ ⟨5,3,1⟩ plan1390 0 0 = true := by decide +kernel
theorem block1391_0_0 : evaluate ⟨8,5,1⟩ ⟨5,4,1⟩ plan1391 0 0 = true := by decide +kernel
theorem block1392_0_0 : evaluate ⟨8,5,1⟩ ⟨6,3,1⟩ plan1392 0 0 = true := by decide +kernel
theorem block1393_0_0 : evaluate ⟨8,5,1⟩ ⟨7,3,1⟩ plan1393 0 0 = true := by decide +kernel
theorem block1550_0_0 : evaluate ⟨8,5,1⟩ ⟨5,5,1⟩ plan1550 0 0 = true := by decide +kernel
theorem block1561_0_0 : evaluate ⟨8,5,1⟩ ⟨5,1,1⟩ plan1561 0 0 = true := by decide +kernel
theorem block1656_0_0 : evaluate ⟨8,5,1⟩ ⟨4,4,1⟩ plan1656 0 0 = true := by decide +kernel
theorem block1657_0_0 : evaluate ⟨8,5,1⟩ ⟨6,2,1⟩ plan1657 0 0 = true := by decide +kernel
theorem block1916_0_0 : evaluate ⟨8,5,1⟩ ⟨3,4,1⟩ plan1916 0 0 = true := by decide +kernel
theorem block1917_0_0 : evaluate ⟨8,5,1⟩ ⟨7,2,1⟩ plan1917 0 0 = true := by decide +kernel
theorem block2014_0_0 : evaluate ⟨8,5,1⟩ ⟨4,5,1⟩ plan2014 0 0 = true := by decide +kernel
theorem block2027_0_0 : evaluate ⟨8,5,1⟩ ⟨6,1,1⟩ plan2027 0 0 = true := by decide +kernel
theorem block2231_0_0 : evaluate ⟨8,5,1⟩ ⟨8,2,1⟩ plan2231 0 0 = true := by decide +kernel
theorem block2350_0_0 : evaluate ⟨8,5,1⟩ ⟨3,5,1⟩ plan2350 0 0 = true := by decide +kernel
theorem block2370_0_0 : evaluate ⟨8,5,1⟩ ⟨7,1,1⟩ plan2370 0 0 = true := by decide +kernel
theorem block2582_0_0 : evaluate ⟨8,5,1⟩ ⟨8,1,1⟩ plan2582 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
