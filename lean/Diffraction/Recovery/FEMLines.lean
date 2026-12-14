import Diffraction.Recovery.ContinuumTrial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integration on the two triangles of a square

The diagonal splits a unit square into two closed triangles. The
derivative on the diagonal can be chosen arbitrarily. The formulas
below use the same convention for both derivative components.
-/

set_option autoImplicit false
noncomputable section
namespace Diffraction.Continuum
open MeasureTheory

theorem edge_ae : ∀ᵐ t ∂edge, t ∈ Set.Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc

theorem integral_edge_id : (∫ t, t ∂edge) = 1/2 := by
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => t^2/2) x x := by
    have hh := ((hasDerivAt_id' x).pow 2).div_const (2 : ℝ)
    rw [show (↑(2 : ℕ) : ℝ) * x ^ (2-1 : ℕ) * 1 / 2 = x by norm_num] at hh
    exact hh
  rw [edge, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (continuous_id.intervalIntegrable _ _)]
  norm_num

/-- A derivative is constant on each side of the diagonal. -/
def ramp (a b x y : ℝ) : ℝ := if x ≤ y then b else a

@[simp] theorem ramp_sq (a b x y : ℝ) :
    ramp a b x y ^ 2 = ramp (a^2) (b^2) x y := by
  unfold ramp
  split <;> rfl

theorem ramp_mul_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {x y f : α → ℝ} (hf : Integrable f μ) (hx : Measurable x) (hy : Measurable y)
    (a b : ℝ) : Integrable (fun z => f z * ramp a b (x z) (y z)) μ := by
  have h := (hf.mul_const a).add ((hf.mul_const (b-a)).indicator (measurableSet_le hx hy))
  refine h.congr (Filter.Eventually.of_forall fun z => ?_)
  simp only [Pi.add_apply, Set.indicator, Set.mem_ofPred_eq, ramp]
  split <;> ring

theorem ramp_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {x y : α → ℝ} (hx : Measurable x) (hy : Measurable y) (a b : ℝ) :
    Integrable (fun z => ramp a b (x z) (y z)) μ := by
  simpa only [one_mul] using ramp_mul_integrable
    (integrable_const (μ := μ) (1 : ℝ)) hx hy a b

theorem integral_ramp (a b : ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (∫ x in Set.Icc 0 s, ramp a b x t) = a*s + (b-a)*min s t := by
  have he : (fun x => ramp a b x t) =
      fun x => a + (Set.Iic t).indicator (fun _ => b-a) x := by
    funext x
    simp only [ramp,Set.indicator,Set.mem_Iic]
    split <;> ring
  have ha : Integrable (fun _ : ℝ => a) (volume.restrict (Set.Icc 0 s)) := integrable_const _
  have hb : Integrable (fun _ : ℝ => b-a) (volume.restrict (Set.Icc 0 s)) := integrable_const _
  have hs' : Set.Iic t ∩ Set.Icc 0 s = Set.Icc 0 (min s t) := by
    ext x
    simp only [Set.mem_inter_iff,Set.mem_Iic,Set.mem_Icc,le_min_iff]
    tauto
  rw [he, integral_add ha (hb.indicator measurableSet_Iic), integral_indicator measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, hs',setIntegral_const,setIntegral_const]
  simp only [Measure.real,Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal hs,
    ENNReal.toReal_ofReal (le_min hs ht),smul_eq_mul]
  ring

/-- The integral of a horizontal derivative against the vertical
derivative of a trial field, or the same formula with axes exchanged. -/
theorem Along.flux {f d : ℝ → ℝ} (hf : Along f d) (a b : ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (∫ x, d x * ramp a b t x ∂edge) = a*(f t-f 0) + b*(f 1-f t) := by
  have he : (fun x => d x * ramp a b t x) =
      fun x => d x*b + (Set.Iio t).indicator (fun y => d y*(a-b)) x := by
    funext x
    simp only [ramp,Set.indicator,Set.mem_Iio,lt_iff_not_ge]
    split_ifs <;> ring
  have hs : Set.Iio t ∩ Set.Icc 0 1 = Set.Ico 0 t := by
    ext x
    simp only [Set.mem_inter_iff,Set.mem_Iio,Set.mem_Icc,Set.mem_Ico]
    constructor
    · exact fun h => ⟨h.2.1,h.1⟩
    · exact fun h => ⟨h.2,h.1,h.2.le.trans ht.2⟩
  rw [he,integral_add (hf.1.mul_const b) ((hf.1.mul_const (a-b)).indicator measurableSet_Iio),
    integral_indicator measurableSet_Iio,edge,Measure.restrict_restrict measurableSet_Iio,
    hs,← integral_Icc_eq_integral_Ico,integral_mul_const,integral_mul_const,
    hf.2 t ht,hf.2 1 ⟨zero_le_one,le_rfl⟩]
  ring

theorem ramp_mean (a b : ℝ) :
    (∫ t, ∫ x, ramp a b x t ∂edge ∂edge) = (a+b)/2 := by
  have hi : Integrable (fun t => t) edge := continuous_id.integrableOn_Icc
  calc
    _ = ∫ t, (a + (b-a)*t) ∂edge := by
      apply integral_congr_ae
      filter_upwards [edge_ae] with t ht
      rw [edge,integral_ramp a b zero_le_one ht.1,mul_one,min_eq_right ht.2]
    _ = _ := by
      rw [integral_add (integrable_const _) (hi.const_mul _),integral_const_mul,integral_edge_id]
      simp only [integral_const,probReal_univ,one_smul]
      ring

theorem ramp_mean_xy (a b : ℝ) :
    (∫ z, ramp a b z.1 z.2 ∂cell) = (a+b)/2 := by
  rw [integral_prod_symm _ (ramp_integrable measurable_fst measurable_snd a b)]
  exact ramp_mean a b

theorem ramp_mean_yx (a b : ℝ) :
    (∫ z, ramp a b z.2 z.1 ∂cell) = (a+b)/2 := by
  rw [integral_prod _ (ramp_integrable measurable_snd measurable_fst a b)]
  exact ramp_mean a b

end Diffraction.Continuum
