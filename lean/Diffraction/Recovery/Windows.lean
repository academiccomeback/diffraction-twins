import Diffraction.Recovery.TwoSegments

/-!
# Uniform square bound for forward difference quotients

For each window the squared slope times its length is at most the
derivative energy in the window. Integrating all the windows costs at
most the window length times the total energy. This second estimate
follows by subtracting two translates of the cumulative energy.
-/

set_option autoImplicit false
noncomputable section
namespace Diffraction.Continuum.Stokes
open MeasureTheory Filter

variable {f d : ℝ → ℝ} {s : ℝ}

theorem LongLine.continuous (hf : LongLine f d) : ContinuousOn f (Set.Icc 0 2) := by
  have h₂ : (0:ℝ) ≤ 2 := by norm_num
  have he : IntervalIntegrable d volume 0 2 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le h₂).mpr hf.integrable
  have hh := (he.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)).continuousOn
  rw [Set.uIcc_of_le h₂] at hh
  refine (continuousOn_const (c := f 0) |>.add hh).congr ?_
  intro t ht
  simp only [Pi.add_apply]
  rw [hf.value t ht,intervalIntegral.integral_of_le ht.1,seg,integral_Icc_eq_integral_Ioc]

def cumulative (d : ℝ → ℝ) (t : ℝ) : ℝ := ∫ y, d y ^ 2 ∂seg 0 t

theorem cumulative_line (hd : Integrable (fun y => d y ^ 2) (seg 0 2)) :
    LongLine (cumulative d) (fun y => d y ^ 2) := by
  refine ⟨hd,fun t _ => ?_⟩
  simp [cumulative,seg]

theorem windows (hd : Integrable (fun y => d y ^ 2) (seg 0 2))
    (hs : 0 < s) (he : s ≤ 1) :
    (∫ y, (cumulative d (y+s) - cumulative d y) ∂edge) ≤ s * cumulative d 2 := by
  let W := cumulative d
  have hi : Integrable W (seg 0 2) :=
    (cumulative_line hd).continuous.integrableOn_compact isCompact_Icc
  have ha : 1+s ≤ 2 := by linarith
  have hv : Integrable W (seg s (1+s)) := hi.mono_measure (seg_mono hs.le ha)
  have hp := seg_move (a := 0) (b := 1) (s := s) (zero_add s) (rfl : 1+s=1+s)
  have h₁ : Integrable W (seg s 1) := hi.mono_measure (seg_mono hs.le one_le_two)
  have h₂ : Integrable W (seg 1 (1+s)) := hi.mono_measure (seg_mono zero_le_one ha)
  have h₃ : Integrable W (seg 0 s) := hi.mono_measure (seg_mono le_rfl (he.trans one_le_two))
  have h₄ : Integrable W edge := hi.mono_measure (seg_mono le_rfl one_le_two)
  have hpos : 0 ≤ ∫ y, W y ∂seg 0 s := integral_nonneg (fun _ => integral_nonneg fun _ => sq_nonneg _)
  have hlast : (∫ y, W y ∂seg 1 (1+s)) ≤ s * W 2 := by
    calc
      _ ≤ ∫ _ : ℝ, W 2 ∂seg 1 (1+s) := by
        refine integral_mono_ae h₂ (integrable_const _) ?_
        filter_upwards [seg_ae 1 (1+s)] with y hy
        exact integral_mono_measure (seg_mono le_rfl (hy.2.trans ha)) (ae_of_all _ fun _ =>
          sq_nonneg _) hd
      _ = _ := by
        rw [seg,setIntegral_const,Measure.real,Real.volume_Icc,add_sub_cancel_left,
          ENNReal.toReal_ofReal hs.le,smul_eq_mul]
  have eq : edge = seg 0 s + seg s 1 := seg_split hs.le he
  change (∫ y, (W (y+s)-W y) ∂edge) ≤ s * W 2
  have ht : Integrable (fun y => W (y+s)) edge := hp.integrable_comp_of_integrable hv
  rw [integral_sub ht h₄,
    show (∫ y, W (y+s) ∂edge) = ∫ y, W y ∂seg s (1+s) from
      move_integral (a := 0) (b := 1) (zero_add s) rfl W,
    seg_split he (le_add_of_nonneg_right hs.le),integral_add_measure h₁ h₂,eq,
    integral_add_measure h₃ h₁]
  linarith

def step (s : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ := (f (y+s) - f y)/s

theorem LongLine.step_continuous (hf : LongLine f d) (hs : 0 < s) (he : s ≤ 1) :
    ContinuousOn (step s f) (Set.Icc 0 1) := by
  have ht : Set.MapsTo (fun y => y+s) (Set.Icc 0 1) (Set.Icc 0 2) := by
    intro y hy
    exact ⟨add_nonneg hy.1 hs.le,by linarith [hy.2]⟩
  exact ((hf.continuous.comp (continuous_id.add continuous_const).continuousOn ht).sub
    (hf.continuous.mono (Set.Icc_subset_Icc_right one_le_two))).div_const s

theorem LongLine.step_bound (hf : LongLine f d)
    (hd : Integrable (fun y => d y ^ 2) (seg 0 2)) (hs : 0 < s) (he : s ≤ 1) :
    (∫ y, step s f y ^ 2 ∂edge) ≤ ∫ y, d y ^ 2 ∂seg 0 2 := by
  have hi : Integrable (fun y => step s f y ^ 2) edge :=
    ((hf.step_continuous hs he).pow 2).integrableOn_compact isCompact_Icc
  have hc : Integrable (cumulative d) (seg 0 2) :=
    (cumulative_line hd).continuous.integrableOn_compact isCompact_Icc
  have hs' := (seg_move (a := 0) (b := 1) (s := s) (zero_add s) (rfl : 1+s=1+s))
    |>.integrable_comp_of_integrable (hc.mono_measure (seg_mono hs.le (by linarith)))
  apply le_of_mul_le_mul_left _ hs
  rw [← integral_const_mul]
  refine le_trans ?_ (windows hd hs he)
  refine integral_mono_ae (hi.const_mul s) (hs'.sub
    (hc.mono_measure (seg_mono le_rfl one_le_two))) ?_
  filter_upwards [edge_ae] with y hy
  have ht : y+s ≤ 2 := by linarith [hy.2]
  change s * step s f y ^ 2 ≤ cumulative d (y+s) - cumulative d y
  rw [(cumulative_line hd).diff hy.1 (le_add_of_nonneg_right hs.le) ht]
  exact hf.bound hd hy.1 hs ht

end Diffraction.Continuum.Stokes

