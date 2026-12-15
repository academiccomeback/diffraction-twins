import Diffraction.Atlas.P25Blank

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
namespace Diffraction.Atlas.P25

theorem empty82 :
    (signatures ex82.s (strip ex82.s ex82.a) 191177 &&&
      signatures ex82.s (strip ex82.s ex82.b) 191177) = 0 := by decide +kernel

theorem empty146 :
    (signatures ex146.s (strip ex146.s ex146.a) 191555 &&&
      signatures ex146.s (strip ex146.s ex146.b) 191555) = 0 := by decide +kernel

end Diffraction.Atlas.P25
