import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (5, 10, 1). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0562_0_0 : evaluate ⟨5,10,1⟩ ⟨5,7,1⟩ plan0562 0 0 = true := by decide +kernel
theorem block0569_0_0 : evaluate ⟨5,10,1⟩ ⟨3,2,1⟩ plan0569 0 0 = true := by decide +kernel
theorem block0570_0_0 : evaluate ⟨5,10,1⟩ ⟨4,9,1⟩ plan0570 0 0 = true := by decide +kernel
theorem block0618_1_0 : evaluate ⟨5,10,1⟩ ⟨3,3,1⟩ plan0618 1 0 = true := by decide +kernel
theorem block0618_1_1 : evaluate ⟨5,10,1⟩ ⟨3,3,1⟩ plan0618 1 1 = true := by decide +kernel
theorem block0619_2_0 : evaluate ⟨5,10,1⟩ ⟨4,8,1⟩ plan0619 2 0 = true := by decide +kernel
theorem block0619_3_2 : evaluate ⟨5,10,1⟩ ⟨4,8,1⟩ plan0619 3 2 = true := by decide +kernel
theorem block0619_3_3 : evaluate ⟨5,10,1⟩ ⟨4,8,1⟩ plan0619 3 3 = true := by decide +kernel
theorem block0619_3_4 : evaluate ⟨5,10,1⟩ ⟨4,8,1⟩ plan0619 3 4 = true := by decide +kernel
theorem block0619_3_5 : evaluate ⟨5,10,1⟩ ⟨4,8,1⟩ plan0619 3 5 = true := by decide +kernel
theorem block0619_2_3 : evaluate ⟨5,10,1⟩ ⟨4,8,1⟩ plan0619 2 3 = true := by decide +kernel
theorem block0774_2_0 : evaluate ⟨5,10,1⟩ ⟨3,4,1⟩ plan0774 2 0 = true := by decide +kernel
theorem block0774_3_2 : evaluate ⟨5,10,1⟩ ⟨3,4,1⟩ plan0774 3 2 = true := by decide +kernel
theorem block0774_3_3 : evaluate ⟨5,10,1⟩ ⟨3,4,1⟩ plan0774 3 3 = true := by decide +kernel
theorem block0774_3_4 : evaluate ⟨5,10,1⟩ ⟨3,4,1⟩ plan0774 3 4 = true := by decide +kernel
theorem block0774_3_5 : evaluate ⟨5,10,1⟩ ⟨3,4,1⟩ plan0774 3 5 = true := by decide +kernel
theorem block0774_2_3 : evaluate ⟨5,10,1⟩ ⟨3,4,1⟩ plan0774 2 3 = true := by decide +kernel
theorem block0775_2_0 : evaluate ⟨5,10,1⟩ ⟨4,7,1⟩ plan0775 2 0 = true := by decide +kernel
theorem block0775_3_2 : evaluate ⟨5,10,1⟩ ⟨4,7,1⟩ plan0775 3 2 = true := by decide +kernel
theorem block0775_3_3 : evaluate ⟨5,10,1⟩ ⟨4,7,1⟩ plan0775 3 3 = true := by decide +kernel
theorem block0775_3_4 : evaluate ⟨5,10,1⟩ ⟨4,7,1⟩ plan0775 3 4 = true := by decide +kernel
theorem block0775_3_5 : evaluate ⟨5,10,1⟩ ⟨4,7,1⟩ plan0775 3 5 = true := by decide +kernel
theorem block0775_2_3 : evaluate ⟨5,10,1⟩ ⟨4,7,1⟩ plan0775 2 3 = true := by decide +kernel
theorem block0815_0_0 : evaluate ⟨5,10,1⟩ ⟨5,6,1⟩ plan0815 0 0 = true := by decide +kernel
theorem block0849_4_0 : evaluate ⟨5,10,1⟩ ⟨3,5,1⟩ plan0849 4 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
