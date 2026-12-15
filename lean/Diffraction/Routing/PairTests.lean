import Diffraction.Routing.Figure6Optics

/-! Figure 6, exact two-toggle counts using the graph certified by
`Atlas.test_iff`. The indices are taken in increasing order. -/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
namespace Diffraction.Routing.Figure6

theorem broken_cert :
    pairs (fun i j => !Atlas.test layout .face (double fa i j)) 70 = 55 := by decide +kernel

theorem bridged_cert :
    pairs (fun i j => Atlas.test layout .face (double fb i j)) 70 = 49 := by decide +kernel

end Diffraction.Routing.Figure6

