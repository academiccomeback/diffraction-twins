import Diffraction.Recovery.VolumeEnergy

/-!
# Ratio bounds for the cell-centered comparison

These estimates are for the discrete equations only. The separate
continuum enclosures use admissible triangle fields.
-/

set_option autoImplicit false
noncomputable section
namespace Diffraction.Volume
open Continuum.Check (refined medium)

/-- The finite-volume conductance ratio at a specified resolution. -/
def ratio (w h m a b d : ℕ) :=
  (network (w*m) (h*m) (refined m (medium w a d))).conductance /
  (network (w*m) (h*m) (refined m (medium w b d))).conductance

namespace Check
variable {w h m a b d eA eB rA rB : ℕ} {l u : ℝ}

theorem ratio_bounds (hw : 0 < w*m) (hd : 0 < d)
    (ha : Certified ⟨w,h,m,a,d⟩ eA rA) (hb : Certified ⟨w,h,m,b,d⟩ eB rB)
    (hp : 0 < lower ⟨w,h,m,b,d⟩ eB rB)
    (hl : l < lower ⟨w,h,m,a,d⟩ eA rA / upper ⟨w,h,m,b,d⟩ eB)
    (hu : upper ⟨w,h,m,a,d⟩ eA / lower ⟨w,h,m,b,d⟩ eB rB < u) :
    l < ratio w h m a b d ∧ ratio w h m a b d < u := by
  let A : Design := ⟨w,h,m,a,d⟩
  let B : Design := ⟨w,h,m,b,d⟩
  have ha' := ha.enclose (t := A) hw hd
  have hb' := hb.enclose (t := B) hw hd
  have hpos : 0 < B.grid.conductance := hp.trans_le hb'.1
  have hz : 0 ≤ A.grid.conductance := Grid.le_conductance (A.valid hw hd).energy_nonneg
  have huA : 0 ≤ upper A eA := hz.trans ha'.2
  change l < A.grid.conductance / B.grid.conductance ∧
    A.grid.conductance / B.grid.conductance < u
  exact ⟨hl.trans_le ((div_le_div_of_nonneg_right ha'.1 (hpos.le.trans hb'.2)).trans
    (div_le_div_of_nonneg_left hz hpos hb'.2)),
    lt_of_le_of_lt ((div_le_div_of_nonneg_right ha'.2 hpos.le).trans
      (div_le_div_of_nonneg_left huA hp hb'.1)) hu⟩

end Check
end Diffraction.Volume

