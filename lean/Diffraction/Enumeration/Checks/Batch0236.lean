import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (17, 2, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0547_3_7 : evaluate ⟨17,2,2⟩ ⟨13,1,1⟩ plan0547 3 7 = true := by decide +kernel
theorem block0800_0_0 : evaluate ⟨17,2,2⟩ ⟨5,2,2⟩ plan0800 0 0 = true := by decide +kernel
theorem block0802_1_0 : evaluate ⟨17,2,2⟩ ⟨14,1,1⟩ plan0802 1 0 = true := by decide +kernel
theorem block0802_2_2 : evaluate ⟨17,2,2⟩ ⟨14,1,1⟩ plan0802 2 2 = true := by decide +kernel
theorem block0802_2_3 : evaluate ⟨17,2,2⟩ ⟨14,1,1⟩ plan0802 2 3 = true := by decide +kernel
theorem block1215_0_0 : evaluate ⟨17,2,2⟩ ⟨4,2,2⟩ plan1215 0 0 = true := by decide +kernel
theorem block1227_0_0 : evaluate ⟨17,2,2⟩ ⟨15,1,1⟩ plan1227 0 0 = true := by decide +kernel
theorem block1584_0_0 : evaluate ⟨17,2,2⟩ ⟨3,2,2⟩ plan1584 0 0 = true := by decide +kernel
theorem block1587_0_0 : evaluate ⟨17,2,2⟩ ⟨16,1,1⟩ plan1587 0 0 = true := by decide +kernel
theorem block2038_0_0 : evaluate ⟨17,2,2⟩ ⟨17,1,1⟩ plan2038 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
