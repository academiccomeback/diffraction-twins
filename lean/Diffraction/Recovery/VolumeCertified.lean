import Diffraction.Recovery.VolumeRatio
import Diffraction.Recovery.VolumeFields.Repeater1A
import Diffraction.Recovery.VolumeFields.Repeater1B
import Diffraction.Recovery.VolumeFields.Repeater32A
import Diffraction.Recovery.VolumeFields.Repeater32B
import Diffraction.Recovery.VolumeFields.Plane1A
import Diffraction.Recovery.VolumeFields.Plane1B
import Diffraction.Recovery.VolumeFields.Plane64A
import Diffraction.Recovery.VolumeFields.Plane64B

/-!
# Page 9. Rigorous checks of four finite-volume estimates

The untrusted solver proposes dyadic fields. Exact residual bounds
enclose the minimum of the discrete energy, giving the printed
one-decimal values without any rounding assumption on the solver.
-/

set_option autoImplicit false
noncomputable section
namespace Diffraction.Volume.Check
open Diffraction.Continuum.Check (repeaterA repeaterB)

theorem repeater_1 :
    52139.941185 < ratio 26 9 1 repeaterA repeaterB 1000000 ∧
    ratio 26 9 1 repeaterA repeaterB 1000000 < 52139.941186 := by
  apply ratio_bounds (by decide) (by decide) Repeater1A.checked Repeater1B.checked <;>
    norm_num [lower,upper,errorSq,Design.cols,Design.factor,scale]

theorem repeater_1_rounded :
    |ratio 26 9 1 repeaterA repeaterB 1000000 - 52139.9| < 0.05 := by
  have h := repeater_1
  rw [abs_lt]
  constructor <;> linarith

theorem repeater_32 :
    52711.3953 < ratio 26 9 32 repeaterA repeaterB 1000000 ∧
    ratio 26 9 32 repeaterA repeaterB 1000000 < 52711.3956 := by
  apply ratio_bounds (by decide) (by decide) Repeater32A.checked Repeater32B.checked <;>
    norm_num [lower,upper,errorSq,Design.cols,Design.factor,scale]

theorem repeater_32_rounded :
    |ratio 26 9 32 repeaterA repeaterB 1000000 - 52711.4| < 0.05 := by
  have h := repeater_32
  rw [abs_lt]
  constructor <;> linarith

theorem plane_1 :
    66154.499392 < ratio 6 9 1 pa pb 1000000 ∧
    ratio 6 9 1 pa pb 1000000 < 66154.499393 := by
  apply ratio_bounds (by decide) (by decide) Plane1A.checked Plane1B.checked <;>
    norm_num [lower,upper,errorSq,Design.cols,Design.factor,scale]

theorem plane_1_rounded :
    |ratio 6 9 1 pa pb 1000000 - 66154.5| < 0.05 := by
  have h := plane_1
  rw [abs_lt]
  constructor <;> linarith

theorem plane_64 :
    24137.849685 < ratio 6 9 64 pa pb 1000000 ∧
    ratio 6 9 64 pa pb 1000000 < 24137.849689 := by
  apply ratio_bounds (by decide) (by decide) Plane64A.checked Plane64B.checked <;>
    norm_num [lower,upper,errorSq,Design.cols,Design.factor,scale]

theorem plane_64_rounded :
    |ratio 6 9 64 pa pb 1000000 - 24137.8| < 0.05 := by
  have h := plane_64
  rw [abs_lt]
  constructor <;> linarith

end Diffraction.Volume.Check

