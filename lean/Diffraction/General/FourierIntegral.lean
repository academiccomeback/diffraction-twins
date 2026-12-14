import Diffraction.General.FourierGrid
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous Parseval on one period

Both axes have period one in cycles per lattice spacing. The Lebesgue
integral over this rectangle already has total measure one.
-/

set_option autoImplicit false
noncomputable section
namespace Diffraction.General
open MeasureTheory Finset
open scoped Real

theorem integral_phase (x : ℤ) :
    (∫ u in (0:ℝ)..1, phase u x) = if x = 0 then 1 else 0 := by
  by_cases hx : x = 0
  · simp [hx]
  rw [if_neg hx]
  let c := (x:ℂ) * (2 * π * Complex.I)
  have hc : c ≠ 0 := mul_ne_zero (by exact_mod_cast hx)
    (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero)
  have he (u : ℝ) : phase u x = Complex.exp (c * u) := by
    unfold phase c
    congr 1
    ring
  have hd (u : ℝ) : HasDerivAt (fun t : ℝ => Complex.exp (c * t) / c)
      (Complex.exp (c * u)) u := by
    have hf := ((((hasDerivAt_id' u).ofReal_comp).const_mul c).cexp).div_const c
    simpa only [Complex.ofReal_one, mul_one, mul_div_cancel_right₀ _ hc] using hf
  have hi : IntervalIntegrable (fun t : ℝ => Complex.exp (c * t)) volume 0 1 :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
  simp_rw [he]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) hi]
  simp [c,Complex.exp_int_mul_two_pi_mul_I]

private theorem integral_axis (s : Finset ℤ) (f : ℤ → ℂ) (hf : 0 ∉ s → f 0 = 0) :
    (∫ u in (0:ℝ)..1, ∑ x ∈ s, f x * phase u x) = f 0 := by
  have hi (x : ℤ) (_ : x ∈ s) : IntervalIntegrable (fun u => f x * phase u x) volume 0 1 := by
    apply Continuous.intervalIntegrable
    unfold phase
    fun_prop
  rw [intervalIntegral.integral_finsetSum (f := fun x u => f x * phase u x) hi]
  simp_rw [intervalIntegral.integral_const_mul, integral_phase]
  rw [sum_eq_single 0]
  · simp
  · intro x _ hx
    simp [hx]
  · intro hx
    simp [hf hx]

/-- The mean amplitude selects the origin coefficient. -/
theorem integral_fourierEval (p : XY) :
    (∫ v in (0:ℝ)..1, ∫ u in (0:ℝ)..1, fourierEval u v p) = (atXY p 0 0 : ℂ) := by
  have h (v : ℝ) : (∫ u in (0:ℝ)..1, fourierEval u v p) = rowEval v (p.coeff 0) := by
    apply integral_axis (Columns p) (fun x => rowEval v (p.coeff x))
    intro hz
    rw [Finsupp.notMem_support_iff.mp hz, map_zero]
  simp_rw [h]
  apply integral_axis (p.coeff 0).coeff.support (fun y => (atXY p 0 y : ℂ))
  intro hz
  rw [atXY, Finsupp.notMem_support_iff.mp hz, Int.cast_zero]

theorem integral_intensity (p : XY) :
    (∫ v in (0:ℝ)..1, ∫ u in (0:ℝ)..1, intensity p u v) = (energy p : ℝ) := by
  apply Complex.ofReal_injective
  simp_rw [← intervalIntegral.integral_ofReal, ← fourierEval_corr]
  rw [integral_fourierEval, corr_origin, Complex.ofReal_intCast]

/-- The normalized integral of squared intensity differences on the
whole frequency torus equals the same integer as the padded grid. -/
theorem integral_parseval (p q : XY) :
    (∫ v in (0:ℝ)..1, ∫ u in (0:ℝ)..1, (intensity p u v - intensity q u v)^2) =
      (energy (corr p - corr q) : ℝ) := by
  simpa only [intensity_corr_sub] using integral_intensity (corr p - corr q)

theorem grid_eq_integral {w h : ℕ} {p q : XY} (hw : 1 ≤ w) (hh : 1 ≤ h)
    (hp : InBox w h p) (hq : InBox w h q) :
    meanSq (gridIntensity w h p) (gridIntensity w h q) =
      ∫ v in (0:ℝ)..1, ∫ u in (0:ℝ)..1, (intensity p u v - intensity q u v)^2 := by
  rw [grid_parseval hw hh hp hq, integral_parseval]

end Diffraction.General
