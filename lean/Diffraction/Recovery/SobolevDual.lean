import Diffraction.Recovery.SobolevDeterminant
import Diffraction.Recovery.FEMDual

/-!
# The weighted determinant inequality for arbitrary linewise fields

The determinant identity pairs any left-to-right potential with any
bottom-to-top potential. The weighted square below gives the product
bound and a lower bound on the conductance at every reciprocal competitor.
-/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Continuum
open MeasureTheory Finset

variable {w h i j : ℕ} {u v : Potential} {σ : Conductivity}

private theorem local_square (hu : Admissible w h u) (hv : Transverse w h v)
    (hi : i < w) (hj : j < h) {s : ℝ} (hs : 0 < s) (k : ℝ) :
    2*k * (∫ z, (u.dx i j z*v.dy i j z - u.dy i j z*v.dx i j z) ∂cell) ≤
      s * cellEnergy u i j + k^2 * (1/s) * cellEnergy v i j := by
  obtain ⟨_,hx,hy⟩ := hu.square i hi j hj
  obtain ⟨_,hX,hY⟩ := hv.square i hi j hj
  have ha := (hx.2.add hy.2).const_mul s
  have hb := (hX.2.add hY.2).const_mul (k^2*(1/s))
  have hd := ((hx.mul hY).sub (hy.mul hX)).const_mul (2*k)
  simp only [Pi.add_apply,Pi.sub_apply] at ha hb hd
  unfold cellEnergy
  simp_rw [← integral_const_mul]
  rw [← integral_add ha hb]
  refine integral_mono hd (ha.add hb) fun z => ?_
  simp only
  field_simp
  nlinarith only [sq_nonneg (s*u.dx i j z-k*v.dy i j z),
    sq_nonneg (s*u.dy i j z+k*v.dx i j z)]

theorem sobolev_square (hw : 0 < w) (hh : 0 < h) (hσ : ∀ i j, 0 < σ i j)
    (hu : Admissible w h u) (hv : Transverse w h v) (k : ℝ) :
    2*k ≤ energy w h σ u + k^2 * energy w h (reciprocal σ) v := by
  calc
    _ = 2*k * ∑ j ∈ range h, ∑ i ∈ range w,
        (∫ z, (u.dx i j z*v.dy i j z-u.dy i j z*v.dx i j z) ∂cell) := by
      rw [sobolev_determinant hw hh hu hv,mul_one]
    _ ≤ _ := by
      simp only [energy,reciprocal,mul_sum,← sum_add_distrib,← mul_assoc]
      exact sum_le_sum fun _ hj => sum_le_sum fun _ hi =>
        local_square hu hv (mem_range.mp hi) (mem_range.mp hj) (hσ _ _) k

theorem transverse_positive (hw : 0 < w) (hh : 0 < h) (hσ : ∀ i j, 0 < σ i j)
    (hv : Transverse w h v) : 0 < energy w h (reciprocal σ) v := by
  let u := trial (fun _ => 1/(w:ℝ))
  have hu : Admissible w h u := trial_admissible hw (uniform_slope hw)
  have he := sobolev_square hw hh hσ hu hv (energy w h σ u + 1)
  by_contra! hneg
  have hzero := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (energy w h σ u+1)) hneg
  have hp := energy_nonneg w h (σ := σ) (fun i j => (hσ i j).le) u
  linarith only [he,hzero,hp]

theorem sobolev_lower (hw : 0 < w) (hh : 0 < h) (hσ : ∀ i j, 0 < σ i j)
    (hv : Transverse w h v) :
    1 / energy w h (reciprocal σ) v ≤ conductance w h σ := by
  let D := energy w h (reciprocal σ) v
  have hd : 0 < D := transverse_positive hw hh hσ hv
  apply le_conductance hw
  intro u hu
  have he : 2*(1/D) ≤ energy w h σ u + (1/D)^2*D := sobolev_square hw hh hσ hu hv _
  have eq : (1/D)^2*D = 1/D := by field_simp
  change 1/D ≤ _
  linarith only [he,eq]

theorem sobolev_weighted (hw : 0 < w) (hh : 0 < h) (hσ : ∀ i j, 0 < σ i j)
    (hu : Admissible w h u) (hv : Transverse w h v) :
    1 ≤ energy w h σ u * energy w h (reciprocal σ) v :=
  (div_le_iff₀ (transverse_positive hw hh hσ hv)).mp <|
    (sobolev_lower hw hh hσ hv).trans (conductance_le (fun i j => (hσ i j).le) hu)

theorem sobolev_enclosure {σA σB : Conductivity} {a a' b b' : Potential}
    (hw : 0 < w) (hh : 0 < h)
    (hA : ∀ i j, 0 < σA i j) (hB : ∀ i j, 0 < σB i j)
    (ha : Admissible w h a) (ha' : Transverse w h a')
    (hb : Admissible w h b) (hb' : Transverse w h b') :
    1 / (energy w h (reciprocal σA) a' * energy w h σB b) ≤ conductance w h σA / conductance w h σB ∧
    conductance w h σA / conductance w h σB ≤ energy w h σA a * energy w h (reciprocal σB) b' := by
  have la := sobolev_lower hw hh hA ha'
  have lb := sobolev_lower hw hh hB hb'
  have ua := conductance_le (σ := σA) (fun i j => (hA i j).le) ha
  have ub := conductance_le (σ := σB) (fun i j => (hB i j).le) hb
  have pa := one_div_pos.mpr (transverse_positive hw hh hA ha')
  have pb := one_div_pos.mpr (transverse_positive hw hh hB hb')
  constructor
  · rw [← div_div]
    exact (div_le_div_of_nonneg_left pa.le (pb.trans_le lb) ub).trans
      (div_le_div_of_nonneg_right la (pb.le.trans lb))
  · apply le_trans (div_le_div_of_nonneg_right ua (pb.le.trans lb))
    simpa only [div_div_eq_mul_div,div_one] using
      (div_le_div_of_nonneg_left (pa.le.trans (la.trans ua)) pb lb)

end Diffraction.Continuum

