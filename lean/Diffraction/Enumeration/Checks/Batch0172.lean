import Diffraction.Enumeration.Checks.Schedules

/-! Kernel decisions for box (14, 2, 2). Each block fixes a prefix of the free bits. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Enumeration.Checks

open Matrix

theorem block0035_0_0 : evaluate ⟨14,2,2⟩ ⟨4,1,1⟩ plan0035 0 0 = true := by decide +kernel
theorem block0062_0_0 : evaluate ⟨14,2,2⟩ ⟨11,2,2⟩ plan0062 0 0 = true := by decide +kernel
theorem block0063_0_0 : evaluate ⟨14,2,2⟩ ⟨5,1,1⟩ plan0063 0 0 = true := by decide +kernel
theorem block0092_0_0 : evaluate ⟨14,2,2⟩ ⟨10,2,2⟩ plan0092 0 0 = true := by decide +kernel
theorem block0093_0_0 : evaluate ⟨14,2,2⟩ ⟨6,1,1⟩ plan0093 0 0 = true := by decide +kernel
theorem block0163_0_0 : evaluate ⟨14,2,2⟩ ⟨9,2,2⟩ plan0163 0 0 = true := by decide +kernel
theorem block0164_0_0 : evaluate ⟨14,2,2⟩ ⟨7,1,1⟩ plan0164 0 0 = true := by decide +kernel
theorem block0287_0_0 : evaluate ⟨14,2,2⟩ ⟨8,2,2⟩ plan0287 0 0 = true := by decide +kernel
theorem block0289_0_0 : evaluate ⟨14,2,2⟩ ⟨8,1,1⟩ plan0289 0 0 = true := by decide +kernel
theorem block0552_0_0 : evaluate ⟨14,2,2⟩ ⟨7,2,2⟩ plan0552 0 0 = true := by decide +kernel
theorem block0555_0_0 : evaluate ⟨14,2,2⟩ ⟨9,1,1⟩ plan0555 0 0 = true := by decide +kernel
theorem block0807_0_0 : evaluate ⟨14,2,2⟩ ⟨6,2,2⟩ plan0807 0 0 = true := by decide +kernel
theorem block0810_0_0 : evaluate ⟨14,2,2⟩ ⟨10,1,1⟩ plan0810 0 0 = true := by decide +kernel
theorem block0923_1_0 : evaluate ⟨14,2,2⟩ ⟨8,1,2⟩ plan0923 1 0 = true := by decide +kernel
theorem block0923_2_2 : evaluate ⟨14,2,2⟩ ⟨8,1,2⟩ plan0923 2 2 = true := by decide +kernel
theorem block0923_2_3 : evaluate ⟨14,2,2⟩ ⟨8,1,2⟩ plan0923 2 3 = true := by decide +kernel
theorem block0924_1_0 : evaluate ⟨14,2,2⟩ ⟨8,2,1⟩ plan0924 1 0 = true := by decide +kernel
theorem block0924_2_2 : evaluate ⟨14,2,2⟩ ⟨8,2,1⟩ plan0924 2 2 = true := by decide +kernel
theorem block0924_2_3 : evaluate ⟨14,2,2⟩ ⟨8,2,1⟩ plan0924 2 3 = true := by decide +kernel
theorem block0925_0_0 : evaluate ⟨14,2,2⟩ ⟨9,1,2⟩ plan0925 0 0 = true := by decide +kernel
theorem block0926_0_0 : evaluate ⟨14,2,2⟩ ⟨9,2,1⟩ plan0926 0 0 = true := by decide +kernel
theorem block0938_1_0 : evaluate ⟨14,2,2⟩ ⟨7,1,2⟩ plan0938 1 0 = true := by decide +kernel
theorem block0938_1_1 : evaluate ⟨14,2,2⟩ ⟨7,1,2⟩ plan0938 1 1 = true := by decide +kernel
theorem block0939_1_0 : evaluate ⟨14,2,2⟩ ⟨7,2,1⟩ plan0939 1 0 = true := by decide +kernel
theorem block0939_1_1 : evaluate ⟨14,2,2⟩ ⟨7,2,1⟩ plan0939 1 1 = true := by decide +kernel
theorem block0940_0_0 : evaluate ⟨14,2,2⟩ ⟨10,1,2⟩ plan0940 0 0 = true := by decide +kernel
theorem block0941_0_0 : evaluate ⟨14,2,2⟩ ⟨10,2,1⟩ plan0941 0 0 = true := by decide +kernel
theorem block0945_0_0 : evaluate ⟨14,2,2⟩ ⟨6,1,2⟩ plan0945 0 0 = true := by decide +kernel
theorem block0946_0_0 : evaluate ⟨14,2,2⟩ ⟨6,2,1⟩ plan0946 0 0 = true := by decide +kernel
theorem block0947_0_0 : evaluate ⟨14,2,2⟩ ⟨11,1,2⟩ plan0947 0 0 = true := by decide +kernel
theorem block0948_0_0 : evaluate ⟨14,2,2⟩ ⟨11,2,1⟩ plan0948 0 0 = true := by decide +kernel
theorem block0957_0_0 : evaluate ⟨14,2,2⟩ ⟨5,1,2⟩ plan0957 0 0 = true := by decide +kernel
theorem block0958_0_0 : evaluate ⟨14,2,2⟩ ⟨5,2,1⟩ plan0958 0 0 = true := by decide +kernel
theorem block0959_0_0 : evaluate ⟨14,2,2⟩ ⟨12,1,2⟩ plan0959 0 0 = true := by decide +kernel
theorem block0960_0_0 : evaluate ⟨14,2,2⟩ ⟨12,2,1⟩ plan0960 0 0 = true := by decide +kernel
theorem block0963_0_0 : evaluate ⟨14,2,2⟩ ⟨4,1,2⟩ plan0963 0 0 = true := by decide +kernel
theorem block0964_0_0 : evaluate ⟨14,2,2⟩ ⟨4,2,1⟩ plan0964 0 0 = true := by decide +kernel
theorem block0965_0_0 : evaluate ⟨14,2,2⟩ ⟨13,1,2⟩ plan0965 0 0 = true := by decide +kernel

end Diffraction.Enumeration.Checks
