import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (17, 2, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0347_2_1 : evaluate ⟨17,2,2⟩ ⟨7,2,1⟩ plan0347 2 1 = true := by decide +kernel
theorem block0347_3_4 : evaluate ⟨17,2,2⟩ ⟨7,2,1⟩ plan0347 3 4 = true := by decide +kernel
theorem block0347_3_5 : evaluate ⟨17,2,2⟩ ⟨7,2,1⟩ plan0347 3 5 = true := by decide +kernel
theorem block0347_3_6 : evaluate ⟨17,2,2⟩ ⟨7,2,1⟩ plan0347 3 6 = true := by decide +kernel
theorem block0347_3_7 : evaluate ⟨17,2,2⟩ ⟨7,2,1⟩ plan0347 3 7 = true := by decide +kernel
theorem block0348_0_0 : evaluate ⟨17,2,2⟩ ⟨13,1,2⟩ plan0348 0 0 = true := by decide +kernel
theorem block0349_0_0 : evaluate ⟨17,2,2⟩ ⟨13,2,1⟩ plan0349 0 0 = true := by decide +kernel
theorem block0355_1_0 : evaluate ⟨17,2,2⟩ ⟨6,1,2⟩ plan0355 1 0 = true := by decide +kernel
theorem block0355_2_2 : evaluate ⟨17,2,2⟩ ⟨6,1,2⟩ plan0355 2 2 = true := by decide +kernel
theorem block0355_2_3 : evaluate ⟨17,2,2⟩ ⟨6,1,2⟩ plan0355 2 3 = true := by decide +kernel
theorem block0356_1_0 : evaluate ⟨17,2,2⟩ ⟨6,2,1⟩ plan0356 1 0 = true := by decide +kernel
theorem block0356_2_2 : evaluate ⟨17,2,2⟩ ⟨6,2,1⟩ plan0356 2 2 = true := by decide +kernel
theorem block0356_2_3 : evaluate ⟨17,2,2⟩ ⟨6,2,1⟩ plan0356 2 3 = true := by decide +kernel
theorem block0357_0_0 : evaluate ⟨17,2,2⟩ ⟨14,1,2⟩ plan0357 0 0 = true := by decide +kernel
theorem block0358_0_0 : evaluate ⟨17,2,2⟩ ⟨14,2,1⟩ plan0358 0 0 = true := by decide +kernel
theorem block0359_0_0 : evaluate ⟨17,2,2⟩ ⟨5,1,2⟩ plan0359 0 0 = true := by decide +kernel
theorem block0360_0_0 : evaluate ⟨17,2,2⟩ ⟨5,2,1⟩ plan0360 0 0 = true := by decide +kernel
theorem block0361_0_0 : evaluate ⟨17,2,2⟩ ⟨15,1,2⟩ plan0361 0 0 = true := by decide +kernel
theorem block0362_0_0 : evaluate ⟨17,2,2⟩ ⟨15,2,1⟩ plan0362 0 0 = true := by decide +kernel
theorem block0366_0_0 : evaluate ⟨17,2,2⟩ ⟨4,1,2⟩ plan0366 0 0 = true := by decide +kernel
theorem block0367_0_0 : evaluate ⟨17,2,2⟩ ⟨4,2,1⟩ plan0367 0 0 = true := by decide +kernel
theorem block0368_0_0 : evaluate ⟨17,2,2⟩ ⟨16,1,2⟩ plan0368 0 0 = true := by decide +kernel
theorem block0369_0_0 : evaluate ⟨17,2,2⟩ ⟨16,2,1⟩ plan0369 0 0 = true := by decide +kernel
theorem block0373_0_0 : evaluate ⟨17,2,2⟩ ⟨3,1,2⟩ plan0373 0 0 = true := by decide +kernel
theorem block0374_0_0 : evaluate ⟨17,2,2⟩ ⟨3,2,1⟩ plan0374 0 0 = true := by decide +kernel
theorem block0543_0_0 : evaluate ⟨17,2,2⟩ ⟨6,2,2⟩ plan0543 0 0 = true := by decide +kernel
theorem block0547_1_0 : evaluate ⟨17,2,2⟩ ⟨13,1,1⟩ plan0547 1 0 = true := by decide +kernel
theorem block0547_3_4 : evaluate ⟨17,2,2⟩ ⟨13,1,1⟩ plan0547 3 4 = true := by decide +kernel
theorem block0547_3_5 : evaluate ⟨17,2,2⟩ ⟨13,1,1⟩ plan0547 3 5 = true := by decide +kernel
theorem block0547_3_6 : evaluate ⟨17,2,2⟩ ⟨13,1,1⟩ plan0547 3 6 = true := by decide +kernel

end Diffraction.Enumeration.Checks
