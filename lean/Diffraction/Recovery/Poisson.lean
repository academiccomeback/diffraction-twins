import Diffraction.Recovery.Spectrum

/-!
# Poisson count model and the noise scale

For any nonnegative real mean the weights below give a probability
distribution on natural counts. Its moments give the standard deviation
of the reduced measurement. No approximation enters these identities.
-/

set_option autoImplicit false
noncomputable section
namespace Diffraction.Recovery.Shot
open Finset

def pmf (μ : ℝ) (n : ℕ) := Real.exp (-μ) * (μ^n / n.factorial)

theorem normalized (μ : ℝ) : HasSum (pmf μ) 1 := by
  have h := (NormedSpace.expSeries_div_hasSum_exp μ).mul_left (Real.exp (-μ))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add,neg_add_cancel, Real.exp_zero] at h
  exact h

theorem pmf_nonneg {μ : ℝ} (h : 0 ≤ μ) (n : ℕ) : 0 ≤ pmf μ n := by
  exact mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg h _) (Nat.cast_nonneg _))

theorem pmf_pos {μ : ℝ} (h : 0 < μ) (n : ℕ) : 0 < pmf μ n := by
  exact mul_pos (Real.exp_pos _) (div_pos (pow_pos h _) (by exact_mod_cast n.factorial_pos))

theorem recurrence (μ : ℝ) (n : ℕ) : ((n:ℝ)+1)*pmf μ (n+1) = μ*pmf μ n := by
  have h : ((n:ℝ)+1) ≠ 0 := by positivity
  have hf : (n.factorial:ℝ) ≠ 0 := by exact_mod_cast (n.factorial_pos).ne'
  simp only [pmf,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
  field_simp

theorem mean (μ : ℝ) : HasSum (fun n : ℕ => (n:ℝ)*pmf μ n) μ := by
  rw [← hasSum_nat_add_iff' 1]
  simpa only [sum_range_one,Nat.cast_zero,zero_mul,sub_zero,Nat.cast_add,Nat.cast_one,
    recurrence,mul_one] using (normalized μ).mul_left μ

theorem moment (μ : ℝ) : HasSum (fun n : ℕ => ((n:ℝ)-1)*(n*pmf μ n)) (μ*μ) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [sum_range_one,Nat.cast_zero,zero_mul,mul_zero,sub_zero,Nat.cast_add,Nat.cast_one,
    add_sub_cancel_right,recurrence]
  convert! (mean μ).mul_left μ using 1
  ext n
  ring

theorem reduced_mean {t I : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ => (n/t)*pmf (t*I) n) I := by
  convert! (mean (t*I)).mul_left t⁻¹ using 1
  · ext n
    ring
  · field_simp

theorem variance {t I : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ => (n/t - I)^2*pmf (t*I) n) (I/t) := by
  have h := (((moment (t*I)).add ((mean (t*I)).mul_left (1-2*t*I))).add
    ((normalized (t*I)).mul_left ((t*I)^2))).mul_left (t^2)⁻¹
  convert! h using 1
  · ext n
    field_simp
    ring
  · field_simp
    ring

theorem deviation {t I : ℝ} (ht : 0 < t) :
    Real.sqrt (∑' n : ℕ, (n/t - I)^2*pmf (t*I) n) = Real.sqrt (I/t) := by
  rw [(variance ht).tsum_eq]

def restrict (p : ℕ → Bool) (f : ℕ → ℝ) (n : ℕ) := if p n then f n else 0

theorem restrict_bounds {f : ℕ → ℝ} (h : ∀ n, 0 ≤ f n) (p : ℕ → Bool) (n : ℕ) :
    0 ≤ restrict p f n ∧ restrict p f n ≤ f n := by
  unfold restrict
  split <;> simp [h n]

def chance (μ : ℝ) (p : ℕ → Bool) := ∑' n, restrict p (pmf μ) n

theorem chance_sum {μ : ℝ} (h : 0 ≤ μ) (p : ℕ → Bool) :
    HasSum (restrict p (pmf μ)) (chance μ p) := by
  exact (Summable.of_nonneg_of_le (fun n => (restrict_bounds (pmf_nonneg h) p n).1)
    (fun n => (restrict_bounds (pmf_nonneg h) p n).2) (normalized μ).summable).hasSum

theorem chance_true (μ : ℝ) : chance μ (fun _ => true) = 1 := by
  simp only [chance,restrict,if_true,(normalized μ).tsum_eq]

theorem chance_nonneg {μ : ℝ} (h : 0 ≤ μ) (p : ℕ → Bool) : 0 ≤ chance μ p :=
  tsum_nonneg fun n => (restrict_bounds (pmf_nonneg h) p n).1

end Diffraction.Recovery.Shot

