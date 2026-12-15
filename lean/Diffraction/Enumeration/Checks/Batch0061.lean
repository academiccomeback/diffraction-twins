import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (10, 5, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0165_0_0 : evaluate ⟨10,5,1⟩ ⟨4,1,1⟩ plan0165 0 0 = true := by decide +kernel
theorem block0186_0_0 : evaluate ⟨10,5,1⟩ ⟨3,2,1⟩ plan0186 0 0 = true := by decide +kernel
theorem block0187_0_0 : evaluate ⟨10,5,1⟩ ⟨9,4,1⟩ plan0187 0 0 = true := by decide +kernel
theorem block0308_0_0 : evaluate ⟨10,5,1⟩ ⟨4,2,1⟩ plan0308 0 0 = true := by decide +kernel
theorem block0309_0_0 : evaluate ⟨10,5,1⟩ ⟨8,4,1⟩ plan0309 0 0 = true := by decide +kernel
theorem block0396_0_0 : evaluate ⟨10,5,1⟩ ⟨7,5,1⟩ plan0396 0 0 = true := by decide +kernel
theorem block0401_0_0 : evaluate ⟨10,5,1⟩ ⟨5,1,1⟩ plan0401 0 0 = true := by decide +kernel
theorem block0471_2_0 : evaluate ⟨10,5,1⟩ ⟨5,2,1⟩ plan0471 2 0 = true := by decide +kernel
theorem block0471_3_2 : evaluate ⟨10,5,1⟩ ⟨5,2,1⟩ plan0471 3 2 = true := by decide +kernel
theorem block0471_3_3 : evaluate ⟨10,5,1⟩ ⟨5,2,1⟩ plan0471 3 3 = true := by decide +kernel
theorem block0471_3_4 : evaluate ⟨10,5,1⟩ ⟨5,2,1⟩ plan0471 3 4 = true := by decide +kernel
theorem block0471_3_5 : evaluate ⟨10,5,1⟩ ⟨5,2,1⟩ plan0471 3 5 = true := by decide +kernel
theorem block0471_3_6 : evaluate ⟨10,5,1⟩ ⟨5,2,1⟩ plan0471 3 6 = true := by decide +kernel
theorem block0471_4_14 : evaluate ⟨10,5,1⟩ ⟨5,2,1⟩ plan0471 4 14 = true := by decide +kernel
theorem block0471_4_15 : evaluate ⟨10,5,1⟩ ⟨5,2,1⟩ plan0471 4 15 = true := by decide +kernel
theorem block0472_0_0 : evaluate ⟨10,5,1⟩ ⟨7,4,1⟩ plan0472 0 0 = true := by decide +kernel
theorem block0645_0_0 : evaluate ⟨10,5,1⟩ ⟨3,3,1⟩ plan0645 0 0 = true := by decide +kernel
theorem block0646_0_0 : evaluate ⟨10,5,1⟩ ⟨4,3,1⟩ plan0646 0 0 = true := by decide +kernel
theorem block0647_1_0 : evaluate ⟨10,5,1⟩ ⟨5,3,1⟩ plan0647 1 0 = true := by decide +kernel
theorem block0647_2_2 : evaluate ⟨10,5,1⟩ ⟨5,3,1⟩ plan0647 2 2 = true := by decide +kernel
theorem block0647_2_3 : evaluate ⟨10,5,1⟩ ⟨5,3,1⟩ plan0647 2 3 = true := by decide +kernel
theorem block0648_2_0 : evaluate ⟨10,5,1⟩ ⟨6,2,1⟩ plan0648 2 0 = true := by decide +kernel
theorem block0648_3_2 : evaluate ⟨10,5,1⟩ ⟨6,2,1⟩ plan0648 3 2 = true := by decide +kernel
theorem block0648_3_3 : evaluate ⟨10,5,1⟩ ⟨6,2,1⟩ plan0648 3 3 = true := by decide +kernel
theorem block0648_3_4 : evaluate ⟨10,5,1⟩ ⟨6,2,1⟩ plan0648 3 4 = true := by decide +kernel
theorem block0648_3_5 : evaluate ⟨10,5,1⟩ ⟨6,2,1⟩ plan0648 3 5 = true := by decide +kernel
theorem block0648_4_12 : evaluate ⟨10,5,1⟩ ⟨6,2,1⟩ plan0648 4 12 = true := by decide +kernel

end Diffraction.Enumeration.Checks
