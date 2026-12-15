import Diffraction.Recovery.ContinuumTrial

/-!
# Fast convergence of square-integrable functions

We choose the minimizing sequence so that successive squared distances
decrease at least as fast as `(1/4)^n`. Summing with weights `2^n` then
gives almost everywhere convergence and a single integrable bound on all
the squares. The bound will also apply along almost every coordinate line.
-/

set_option autoImplicit false
noncomputable section
namespace Diffraction.Continuum
open MeasureTheory Filter Topology Finset
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem summable_majorant {f : ℕ → α → ℝ} (hf : ∀ n, Integrable (f n) μ)
    (hp : ∀ n x, 0 ≤ f n x) (hs : Summable fun n => ∫ x, f n x ∂μ) :
    (∀ᵐ x ∂μ, Summable fun n => f n x) ∧ Integrable (fun x => ∑' n, f n x) μ := by
  let g (n : ℕ) (x : α) := ENNReal.ofReal (f n x)
  have hm (n : ℕ) : AEMeasurable (g n) μ := (hf n).aemeasurable.ennreal_ofReal
  have hi : (∫⁻ x, ∑' n, g n x ∂μ) ≠ ∞ := by
    rw [lintegral_tsum hm]
    have eq (n : ℕ) : (∫⁻ x, g n x ∂μ) = ENNReal.ofReal (∫ x, f n x ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal (hf n) (ae_of_all μ (hp n))).symm
    simp_rw [eq]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg (hp n)) hs]
    exact ENNReal.ofReal_ne_top
  have eq (n : ℕ) (x : α) : (g n x).toReal = f n x := ENNReal.toReal_ofReal (hp n x)
  constructor
  · filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) hi] with x hx
    simpa only [eq] using ENNReal.summable_toReal hx.ne
  · have ht := integrable_toReal_of_lintegral_ne_top (AEMeasurable.tsum hm) hi
    have ee (x : α) : (∑' n, g n x).toReal = ∑' n, f n x := by
      rw [ENNReal.tsum_toReal_eq (fun n => show g n x ≠ ∞ from ENNReal.ofReal_ne_top)]
      simp only [eq]
    simpa only [ee] using ht

/-- A weighted squared difference dominates every linear pairing. -/
theorem weighted_product (n : ℕ) (x y : ℝ) :
    2*x*y ≤ 2^n * x^2 + (1/2:ℝ)^n * y^2 := by
  have eq : (2:ℝ)^n * (1/2:ℝ)^n = 1 := by rw [← mul_pow]; norm_num
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^n by positivity)
  nlinarith only [sq_nonneg ((2:ℝ)^n*x-y), congrArg (fun z : ℝ => z * y^2) eq]

def expense (n : ℕ) (x : ℝ) : ℝ := 2^n*x^2 + (1/2:ℝ)^n

theorem expense_nonneg (n : ℕ) (x : ℝ) : 0 ≤ expense n x := by
  unfold expense
  positivity

theorem abs_le_expense (n : ℕ) (x : ℝ) : |x| ≤ expense n x := by
  have h := weighted_product n |x| 1
  rw [sq_abs] at h
  unfold expense
  linarith [abs_nonneg x]

/-- Cauchy-Schwarz with geometric weights. -/
theorem expense_square {x : ℕ → ℝ} (hs : Summable fun n => expense n (x n)) (m : ℕ) :
    (∑ n ∈ range m, x n)^2 ≤ 2 * (∑' n, expense n (x n)) := by
  let y := ∑ n ∈ range m, x n
  have h (n : ℕ) : 2*y*x n ≤ 2 * expense n (x n) + (1/2:ℝ)^n * (y^2/2) := by
    have he : 0 ≤ (1/2:ℝ)^n := by positivity
    unfold expense
    nlinarith only [weighted_product n (x n) (y/2), he]
  have he : (∑ n ∈ range m, (1/2:ℝ)^n) ≤ 2 := by
    have hh := hasSum_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
      (show (1/2:ℝ) < 1 by norm_num)
    apply le_trans (hh.summable.sum_le_tsum (range m) (fun i _ => by positivity))
    rw [hh.tsum_eq]
    norm_num
  have hb := hs.sum_le_tsum (range m) (fun _ _ => expense_nonneg _ _)
  have hsum := sum_le_sum (s := range m) (fun i _ => h i)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← sum_mul] at hsum
  change 2*y*y ≤ _ at hsum
  change y^2 ≤ _
  nlinarith only [hsum, hb, mul_le_mul_of_nonneg_right he (sq_nonneg y)]

end Diffraction.Continuum

