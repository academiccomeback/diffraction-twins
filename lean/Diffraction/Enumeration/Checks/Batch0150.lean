import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (8, 2, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block1621_0_0 : evaluate ⟨8,2,2⟩ ⟨4,1,1⟩ plan1621 0 0 = true := by decide +kernel
theorem block2012_0_0 : evaluate ⟨8,2,2⟩ ⟨5,2,2⟩ plan2012 0 0 = true := by decide +kernel
theorem block2022_0_0 : evaluate ⟨8,2,2⟩ ⟨5,1,1⟩ plan2022 0 0 = true := by decide +kernel
theorem block2265_0_0 : evaluate ⟨8,2,2⟩ ⟨4,2,2⟩ plan2265 0 0 = true := by decide +kernel
theorem block2272_0_0 : evaluate ⟨8,2,2⟩ ⟨6,1,1⟩ plan2272 0 0 = true := by decide +kernel
theorem block2315_0_0 : evaluate ⟨8,2,2⟩ ⟨5,1,2⟩ plan2315 0 0 = true := by decide +kernel
theorem block2316_0_0 : evaluate ⟨8,2,2⟩ ⟨5,2,1⟩ plan2316 0 0 = true := by decide +kernel
theorem block2317_0_0 : evaluate ⟨8,2,2⟩ ⟨6,1,2⟩ plan2317 0 0 = true := by decide +kernel
theorem block2318_0_0 : evaluate ⟨8,2,2⟩ ⟨6,2,1⟩ plan2318 0 0 = true := by decide +kernel
theorem block2323_0_0 : evaluate ⟨8,2,2⟩ ⟨4,1,2⟩ plan2323 0 0 = true := by decide +kernel
theorem block2324_0_0 : evaluate ⟨8,2,2⟩ ⟨4,2,1⟩ plan2324 0 0 = true := by decide +kernel
theorem block2325_0_0 : evaluate ⟨8,2,2⟩ ⟨7,1,2⟩ plan2325 0 0 = true := by decide +kernel
theorem block2326_0_0 : evaluate ⟨8,2,2⟩ ⟨7,2,1⟩ plan2326 0 0 = true := by decide +kernel
theorem block2341_0_0 : evaluate ⟨8,2,2⟩ ⟨3,1,2⟩ plan2341 0 0 = true := by decide +kernel
theorem block2342_0_0 : evaluate ⟨8,2,2⟩ ⟨3,2,1⟩ plan2342 0 0 = true := by decide +kernel
theorem block2476_0_0 : evaluate ⟨8,2,2⟩ ⟨3,2,2⟩ plan2476 0 0 = true := by decide +kernel
theorem block2487_0_0 : evaluate ⟨8,2,2⟩ ⟨7,1,1⟩ plan2487 0 0 = true := by decide +kernel
theorem block2600_0_0 : evaluate ⟨8,2,2⟩ ⟨8,1,1⟩ plan2600 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
