import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem six146_0_0_3_976 : (atRow 146).slice 0 3 976 983 = true := by decide +kernel
theorem six146_0_0_3_983 : (atRow 146).slice 0 3 983 986 = true := by decide +kernel
theorem six146_0_0_3_986 : (atRow 146).slice 0 3 986 989 = true := by decide +kernel
theorem six146_0_0_3_989 : (atRow 146).slice 0 3 989 991 = true := by decide +kernel
theorem six146_0_0_3_991 : (atRow 146).slice 0 3 991 993 = true := by decide +kernel
theorem six146_0_0_3_993 : (atRow 146).slice 0 3 993 995 = true := by decide +kernel
theorem six146_0_0_3_995 : (atRow 146).slice 0 3 995 997 = true := by decide +kernel
theorem six146_0_0_3_997 : (atRow 146).slice 0 3 997 1012 = true := by decide +kernel

end Diffraction.Optics.Checks
