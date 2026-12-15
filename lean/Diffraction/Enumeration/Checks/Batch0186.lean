import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (15, 2, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0020_0_0 : evaluate ⟨15,2,2⟩ ⟨4,1,1⟩ plan0020 0 0 = true := by decide +kernel
theorem block0030_0_0 : evaluate ⟨15,2,2⟩ ⟨12,2,2⟩ plan0030 0 0 = true := by decide +kernel
theorem block0031_0_0 : evaluate ⟨15,2,2⟩ ⟨5,1,1⟩ plan0031 0 0 = true := by decide +kernel
theorem block0049_0_0 : evaluate ⟨15,2,2⟩ ⟨11,2,2⟩ plan0049 0 0 = true := by decide +kernel
theorem block0050_1_0 : evaluate ⟨15,2,2⟩ ⟨6,1,1⟩ plan0050 1 0 = true := by decide +kernel
theorem block0050_2_2 : evaluate ⟨15,2,2⟩ ⟨6,1,1⟩ plan0050 2 2 = true := by decide +kernel
theorem block0050_2_3 : evaluate ⟨15,2,2⟩ ⟨6,1,1⟩ plan0050 2 3 = true := by decide +kernel
theorem block0083_0_0 : evaluate ⟨15,2,2⟩ ⟨10,2,2⟩ plan0083 0 0 = true := by decide +kernel
theorem block0085_0_0 : evaluate ⟨15,2,2⟩ ⟨7,1,1⟩ plan0085 0 0 = true := by decide +kernel
theorem block0133_0_0 : evaluate ⟨15,2,2⟩ ⟨9,2,2⟩ plan0133 0 0 = true := by decide +kernel
theorem block0134_0_0 : evaluate ⟨15,2,2⟩ ⟨8,1,1⟩ plan0134 0 0 = true := by decide +kernel
theorem block0264_0_0 : evaluate ⟨15,2,2⟩ ⟨8,2,2⟩ plan0264 0 0 = true := by decide +kernel
theorem block0266_0_0 : evaluate ⟨15,2,2⟩ ⟨9,1,1⟩ plan0266 0 0 = true := by decide +kernel
theorem block0438_0_0 : evaluate ⟨15,2,2⟩ ⟨7,2,2⟩ plan0438 0 0 = true := by decide +kernel
theorem block0442_0_0 : evaluate ⟨15,2,2⟩ ⟨10,1,1⟩ plan0442 0 0 = true := by decide +kernel
theorem block0685_0_0 : evaluate ⟨15,2,2⟩ ⟨9,1,2⟩ plan0685 0 0 = true := by decide +kernel
theorem block0686_0_0 : evaluate ⟨15,2,2⟩ ⟨9,2,1⟩ plan0686 0 0 = true := by decide +kernel
theorem block0691_2_0 : evaluate ⟨15,2,2⟩ ⟨8,1,2⟩ plan0691 2 0 = true := by decide +kernel
theorem block0691_2_1 : evaluate ⟨15,2,2⟩ ⟨8,1,2⟩ plan0691 2 1 = true := by decide +kernel
theorem block0691_3_4 : evaluate ⟨15,2,2⟩ ⟨8,1,2⟩ plan0691 3 4 = true := by decide +kernel
theorem block0691_3_5 : evaluate ⟨15,2,2⟩ ⟨8,1,2⟩ plan0691 3 5 = true := by decide +kernel
theorem block0691_3_6 : evaluate ⟨15,2,2⟩ ⟨8,1,2⟩ plan0691 3 6 = true := by decide +kernel
theorem block0691_3_7 : evaluate ⟨15,2,2⟩ ⟨8,1,2⟩ plan0691 3 7 = true := by decide +kernel
theorem block0692_2_0 : evaluate ⟨15,2,2⟩ ⟨8,2,1⟩ plan0692 2 0 = true := by decide +kernel
theorem block0692_2_1 : evaluate ⟨15,2,2⟩ ⟨8,2,1⟩ plan0692 2 1 = true := by decide +kernel
theorem block0692_3_4 : evaluate ⟨15,2,2⟩ ⟨8,2,1⟩ plan0692 3 4 = true := by decide +kernel

end Diffraction.Enumeration.Checks
