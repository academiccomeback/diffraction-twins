import Diffraction.Recovery.CellWeak

/-!
# Adjoint translation across a row boundary

The interior part is common to the forward and backward pairings.
The remaining term is a strip integral that cancels with the
corresponding term in a neighboring row.
-/

set_option autoImplicit false
noncomputable section
namespace Diffraction.Continuum.Stokes
open MeasureTheory

def stay (s : ℝ) (f g : PlaneFn) : ℝ :=
  ∫ z, f (z.1,z.2+(-s))*g z ∂band s 1

def cross (s : ℝ) (f g : PlaneFn) : ℝ :=
  ∫ z, f (z.1,z.2+(1-s))*g z ∂band 0 s

variable {f g p q : PlaneFn} {s : ℝ}

theorem up_adjoint (hf : SquareIntegrable f) (hg : SquareIntegrable g)
    (hq : SquareIntegrable q) (hs : 0 < s) (he : s ≤ 1) :
    (∫ z, f z * up s g q z ∂cell) = stay s f g + cross s f q := by
  have hi := hf.mul (up_square hg hq hs he)
  have hl : 0 ≤ 1-s := sub_nonneg.mpr he
  have hr : 1-s ≤ 1 := sub_le_self 1 hs.le
  rw [show cell = band 0 (1-s) + band (1-s) 1 from band_split hl hr,
    integral_add_measure (hi.mono_measure (band_mono le_rfl hr))
      (hi.mono_measure (band_mono hl le_rfl))]
  congr 1
  · unfold stay
    rw [← band_move_integral (a := 0) (b := 1-s) (zero_add s) (sub_add_cancel 1 s)]
    apply integral_congr_ae
    filter_upwards [band_ae _ _] with z hz
    simp only [up_first g q hz.2,add_neg_cancel_right]
  · unfold cross
    rw [← band_move_integral (a := 1-s) (b := 1) (s := s-1) (c := 0) (d := s) (by ring) (by ring)]
    apply integral_congr_ae
    filter_upwards [band_strict] with z hz
    rw [up_last g q hz.1]
    rw [show z.2+(s-1)+(1-s)=z.2 by ring]

theorem down_adjoint (hf : SquareIntegrable f) (hg : SquareIntegrable g)
    (hp : SquareIntegrable p) (hs : 0 < s) (he : s ≤ 1) :
    (∫ z, g z * down s f p z ∂cell) = stay s f g + cross s p g := by
  have hi := hg.mul (down_square hf hp hs he)
  rw [show cell = band 0 s + band s 1 from band_split hs.le he,
    integral_add_measure (hi.mono_measure (band_mono le_rfl he))
      (hi.mono_measure (band_mono hs.le le_rfl)),add_comm]
  congr 1
  · apply integral_congr_ae
    filter_upwards [band_ae _ _] with z hz
    rw [down_first f p hz.1,mul_comm]
  · apply integral_congr_ae
    filter_upwards [band_strict] with z hz
    rw [down_last f p hz.2,mul_comm]

theorem forward_integral (hf : SquareIntegrable f) (hg : SquareIntegrable g)
    (hq : SquareIntegrable q) (hs : 0 < s) (he : s ≤ 1) :
    (∫ z, f z * forward s g q z ∂cell) =
      ((∫ z, f z * up s g q z ∂cell) - (∫ z, f z*g z ∂cell))/s := by
  simp only [forward,← mul_div_assoc,mul_sub,integral_div]
  rw [integral_sub (hf.mul (up_square hg hq hs he)) (hf.mul hg)]

theorem backward_integral (hf : SquareIntegrable f) (hg : SquareIntegrable g)
    (hp : SquareIntegrable p) (hs : 0 < s) (he : s ≤ 1) :
    (∫ z, g z * backward s f p z ∂cell) =
      ((∫ z, f z*g z ∂cell) - (∫ z, g z * down s f p z ∂cell))/s := by
  simp only [backward,← mul_div_assoc,mul_sub,integral_div]
  rw [integral_sub (hg.mul hf) (hg.mul (down_square hf hp hs he))]
  simp only [mul_comm]

end Diffraction.Continuum.Stokes

