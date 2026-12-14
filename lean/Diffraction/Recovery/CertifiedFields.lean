import Diffraction.Recovery.MeshMasks
import Diffraction.Recovery.Fields.Strip1000APrimal
import Diffraction.Recovery.Fields.Strip1000ADual
import Diffraction.Recovery.Fields.Strip1000BPrimal
import Diffraction.Recovery.Fields.Strip1000BDual
import Diffraction.Recovery.Fields.Strip1000000APrimal
import Diffraction.Recovery.Fields.Strip1000000ADual
import Diffraction.Recovery.Fields.Strip1000000BPrimal
import Diffraction.Recovery.Fields.Strip1000000BDual
import Diffraction.Recovery.Fields.Repeater1000APrimal
import Diffraction.Recovery.Fields.Repeater1000ADual
import Diffraction.Recovery.Fields.Repeater1000BPrimal
import Diffraction.Recovery.Fields.Repeater1000BDual
import Diffraction.Recovery.Fields.Repeater1000000APrimal
import Diffraction.Recovery.Fields.Repeater1000000ADual
import Diffraction.Recovery.Fields.Repeater1000000BPrimal
import Diffraction.Recovery.Fields.Repeater1000000BDual
import Diffraction.Recovery.Fields.Long1000APrimal
import Diffraction.Recovery.Fields.Long1000ADual
import Diffraction.Recovery.Fields.Long1000BPrimal
import Diffraction.Recovery.Fields.Long1000BDual
import Diffraction.Recovery.Fields.Long1000000APrimal
import Diffraction.Recovery.Fields.Long1000000ADual
import Diffraction.Recovery.Fields.Long1000000BPrimal
import Diffraction.Recovery.Fields.Long1000000BDual
import Diffraction.Recovery.Fields.Plane1000APrimal
import Diffraction.Recovery.Fields.Plane1000ADual
import Diffraction.Recovery.Fields.Plane1000BPrimal
import Diffraction.Recovery.Fields.Plane1000BDual
import Diffraction.Recovery.Fields.Plane1000000APrimal
import Diffraction.Recovery.Fields.Plane1000000ADual
import Diffraction.Recovery.Fields.Plane1000000BPrimal
import Diffraction.Recovery.Fields.Plane1000000BDual

/-!
# Page 10. Rational enclosures of continuum conductance ratios

Each comparison uses four fields. The mask checks and invariance under
uniform mesh refinement reduce the bounds to the original domains.
All decimal endpoints are exact rational numbers in Lean.
-/

set_option autoImplicit false
noncomputable section
namespace Diffraction.Continuum.Check

theorem strip_1000 :
    39.545 ≤ ratio 12 3 ra rb 1000 ∧
    ratio 12 3 ra rb 1000 ≤ 39.654 := by
  have he := original_enclosure (w := 12) (h := 3) (m := 64)
    (a := ra) (b := rb) (den := 1000) (by decide) (by decide) (by decide) (by decide)
    Strip1000APrimal.checked Strip1000ADual.checked
    Strip1000BPrimal.checked Strip1000BDual.checked
  exact ⟨le_trans (by norm_num [dualValue,primalValue,scale]) he.1,
    le_trans he.2 (by norm_num [dualValue,primalValue,scale])⟩

theorem strip_1000000 :
    38671.389 ≤ ratio 12 3 ra rb 1000000 ∧
    ratio 12 3 ra rb 1000000 ≤ 38743.146 := by
  have he := original_enclosure (w := 12) (h := 3) (m := 64)
    (a := ra) (b := rb) (den := 1000000) (by decide) (by decide) (by decide) (by decide)
    Strip1000000APrimal.checked Strip1000000ADual.checked
    Strip1000000BPrimal.checked Strip1000000BDual.checked
  exact ⟨le_trans (by norm_num [dualValue,primalValue,scale]) he.1,
    le_trans he.2 (by norm_num [dualValue,primalValue,scale])⟩

theorem repeater_1000 :
    53.642 ≤ conductanceA 3 3 (1/1000) / conductanceB 3 3 (1/1000) ∧
    conductanceA 3 3 (1/1000) / conductanceB 3 3 (1/1000) ≤ 53.852 := by
  have he := original_enclosure (w := 26) (h := 9) (m := 32)
    (a := repeaterA) (b := repeaterB) (den := 1000) (by decide) (by decide) (by decide) (by decide)
    Repeater1000APrimal.checked Repeater1000ADual.checked
    Repeater1000BPrimal.checked Repeater1000BDual.checked
  rw [repeater_ratio] at he
  exact ⟨le_trans (by norm_num [dualValue,primalValue,scale]) he.1,
    le_trans he.2 (by norm_num [dualValue,primalValue,scale])⟩

theorem repeater_1000000 :
    52657.716 ≤ conductanceA 3 3 (1/1000000) / conductanceB 3 3 (1/1000000) ∧
    conductanceA 3 3 (1/1000000) / conductanceB 3 3 (1/1000000) ≤ 52771.199 := by
  have he := original_enclosure (w := 26) (h := 9) (m := 32)
    (a := repeaterA) (b := repeaterB) (den := 1000000) (by decide) (by decide) (by decide) (by decide)
    Repeater1000000APrimal.checked Repeater1000000ADual.checked
    Repeater1000000BPrimal.checked Repeater1000000BDual.checked
  rw [repeater_ratio] at he
  exact ⟨le_trans (by norm_num [dualValue,primalValue,scale]) he.1,
    le_trans he.2 (by norm_num [dualValue,primalValue,scale])⟩

theorem long_1000 :
    61.469 ≤ conductanceA 3 10 (1/1000) / conductanceB 3 10 (1/1000) ∧
    conductanceA 3 10 (1/1000) / conductanceB 3 10 (1/1000) ≤ 61.875 := by
  have he := original_enclosure (w := 75) (h := 9) (m := 16)
    (a := longA) (b := longB) (den := 1000) (by decide) (by decide) (by decide) (by decide)
    Long1000APrimal.checked Long1000ADual.checked
    Long1000BPrimal.checked Long1000BDual.checked
  rw [long_ratio] at he
  exact ⟨le_trans (by norm_num [dualValue,primalValue,scale]) he.1,
    le_trans he.2 (by norm_num [dualValue,primalValue,scale])⟩

theorem long_1000000 :
    60584.735 ≤ conductanceA 3 10 (1/1000000) / conductanceB 3 10 (1/1000000) ∧
    conductanceA 3 10 (1/1000000) / conductanceB 3 10 (1/1000000) ≤ 60888.061 := by
  have he := original_enclosure (w := 75) (h := 9) (m := 16)
    (a := longA) (b := longB) (den := 1000000) (by decide) (by decide) (by decide) (by decide)
    Long1000000APrimal.checked Long1000000ADual.checked
    Long1000000BPrimal.checked Long1000000BDual.checked
  rw [long_ratio] at he
  exact ⟨le_trans (by norm_num [dualValue,primalValue,scale]) he.1,
    le_trans he.2 (by norm_num [dualValue,primalValue,scale])⟩

theorem plane_1000 :
    1.920 ≤ ratio 6 9 pa pb 1000 ∧
    ratio 6 9 pa pb 1000 ≤ 27.409 := by
  have he := original_enclosure (w := 6) (h := 9) (m := 64)
    (a := pa) (b := pb) (den := 1000) (by decide) (by decide) (by decide) (by decide)
    Plane1000APrimal.checked Plane1000ADual.checked
    Plane1000BPrimal.checked Plane1000BDual.checked
  exact ⟨le_trans (by norm_num [dualValue,primalValue,scale]) he.1,
    le_trans he.2 (by norm_num [dualValue,primalValue,scale])⟩

theorem plane_1000000 :
    1.948 ≤ ratio 6 9 pa pb 1000000 ∧
    ratio 6 9 pa pb 1000000 ≤ 26422.672 := by
  have he := original_enclosure (w := 6) (h := 9) (m := 64)
    (a := pa) (b := pb) (den := 1000000) (by decide) (by decide) (by decide) (by decide)
    Plane1000000APrimal.checked Plane1000000ADual.checked
    Plane1000000BPrimal.checked Plane1000000BDual.checked
  exact ⟨le_trans (by norm_num [dualValue,primalValue,scale]) he.1,
    le_trans he.2 (by norm_num [dualValue,primalValue,scale])⟩

end Diffraction.Continuum.Check
