import Diffraction.Optics.Assignments

/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

theorem six146_0_0_3_922 : (atRow 146).slice 0 3 922 924 = true := by decide +kernel
theorem six146_0_0_3_924 : (atRow 146).slice 0 3 924 944 = true := by decide +kernel
theorem six146_0_0_3_944 : (atRow 146).slice 0 3 944 949 = true := by decide +kernel
theorem six146_0_0_3_949 : (atRow 146).slice 0 3 949 952 = true := by decide +kernel
theorem six146_0_0_3_952 : (atRow 146).slice 0 3 952 955 = true := by decide +kernel
theorem six146_0_0_3_955 : (atRow 146).slice 0 3 955 958 = true := by decide +kernel
theorem six146_0_0_3_958 : (atRow 146).slice 0 3 958 960 = true := by decide +kernel
theorem six146_0_0_3_960 : (atRow 146).slice 0 3 960 976 = true := by decide +kernel

end Diffraction.Optics.Checks
