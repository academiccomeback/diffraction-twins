import Diffraction.Recovery.SeriesBound

/-!
# A dominating function for a rapidly convergent sequence on one cell
-/

set_option autoImplicit false
noncomputable section
namespace Diffraction.Continuum
open MeasureTheory Filter Topology Finset

abbrev PlaneFn := ℝ × ℝ → ℝ

def limitValue {α : Type*} (F : ℕ → α → ℝ) (x : α) : ℝ :=
  limUnder atTop (fun n => F n x)

lemma tendsto_limitValue {α : Type*} {F : ℕ → α → ℝ} {x : α} {r : ℝ}
    (h : Tendsto (fun n => F n x) atTop (𝓝 r)) :
    Tendsto (fun n => F n x) atTop (𝓝 (limitValue F x)) := by
  rwa [limitValue, h.limUnder_eq]

def increment (F : ℕ → PlaneFn) (n : ℕ) (z : ℝ × ℝ) := F (n+1) z - F n z

structure Rapid (F : ℕ → PlaneFn) : Prop where
  square : ∀ n, SquareIntegrable (F n)
  diff : ∀ n, SquareIntegrable (increment F n)
  cost : ∃ C : ℝ, ∀ n, (∫ z, increment F n z ^ 2 ∂cell) ≤ C * (1/4:ℝ)^n

variable {F : ℕ → PlaneFn}

theorem Rapid.budget (h : Rapid F) :
    (∀ᵐ z ∂cell, Summable fun n => expense n (increment F n z)) ∧
      Integrable (fun z => ∑' n, expense n (increment F n z)) cell := by
  let f (n : ℕ) (z : ℝ × ℝ) := expense n (increment F n z)
  have hi (n : ℕ) : Integrable (f n) cell :=
    (((h.diff n).2.const_mul (2^n)).add (integrable_const ((1/2:ℝ)^n)))
  refine summable_majorant hi (fun n _ => expense_nonneg n _) ?_
  obtain ⟨C,hC⟩ := h.cost
  have hg := summable_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (1/2:ℝ) < 1 by norm_num)
  apply Summable.of_norm_bounded (hg.mul_left (C+1))
  intro n
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => expense_nonneg n _))]
  unfold expense
  rw [integral_add ((h.diff n).2.const_mul _) (integrable_const _), integral_const_mul]
  calc
    _ ≤ 2^n * (C*(1/4:ℝ)^n) + (1/2:ℝ)^n := by
      simp only [integral_const, probReal_univ, one_smul]
      exact add_le_add (mul_le_mul_of_nonneg_left (hC n) (by positivity)) le_rfl
    _ = (C+1) * (1/2:ℝ)^n := by
      rw [mul_left_comm, ← mul_pow]
      norm_num
      ring

theorem Rapid.tendsto (h : Rapid F) :
    ∀ᵐ z ∂cell, Tendsto (fun n => F n z) atTop (𝓝 (limitValue F z)) := by
  filter_upwards [h.budget.1] with z hz
  have hs : Summable fun n => increment F n z :=
    Summable.of_norm_bounded hz fun n => by rw [Real.norm_eq_abs]; exact abs_le_expense _ _
  have ht := hs.hasSum.tendsto_sum_nat
  have eq (m : ℕ) : (∑ i ∈ range m, increment F i z) = F m z - F 0 z :=
    sum_range_sub (fun i => F i z) m
  simp_rw [eq] at ht
  apply tendsto_limitValue (r := (∑' n, increment F n z) + F 0 z)
  simpa only [sub_add_cancel] using ht.add_const (F 0 z)

theorem Rapid.bound (h : Rapid F) :
    ∃ b : PlaneFn, Integrable b cell ∧ ∀ᵐ z ∂cell, ∀ n, F n z ^ 2 ≤ b z := by
  refine ⟨fun z => 2 * F 0 z ^ 2 + 4 * (∑' n, expense n (increment F n z)),
    ((h.square 0).2.const_mul 2).add (h.budget.2.const_mul 4), ?_⟩
  filter_upwards [h.budget.1] with z hz
  intro n
  have hq := expense_square (x := fun i => increment F i z) hz n
  rw [show (∑ i ∈ range n, increment F i z) = F n z - F 0 z from
    sum_range_sub (fun i => F i z) n] at hq
  nlinarith only [hq, sq_nonneg (F n z - 2*F 0 z)]

theorem Rapid.limit_square (h : Rapid F) : SquareIntegrable (limitValue F) := by
  have hm := aestronglyMeasurable_of_tendsto_ae atTop (fun n => (h.square n).1.1) h.tendsto
  obtain ⟨b,hb,he⟩ := h.bound
  have hlim : ∀ᵐ z ∂cell, limitValue F z ^ 2 ≤ b z := by
    filter_upwards [h.tendsto,he] with z hz hh
    exact le_of_tendsto (hz.pow 2) (Eventually.of_forall hh)
  constructor
  · refine ((integrable_const (1:ℝ)).add hb).mono' hm ?_
    filter_upwards [hlim] with z hz
    rw [Real.norm_eq_abs]
    change |limitValue F z| ≤ 1 + b z
    nlinarith only [hz, sq_nonneg (|limitValue F z| - 1), sq_abs (limitValue F z),
      sq_nonneg (limitValue F z)]
  · refine hb.mono' (by simp only [sq]; exact hm.mul hm) ?_
    filter_upwards [hlim] with z hz
    rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]

theorem Rapid.square_integral (h : Rapid F) :
    Tendsto (fun n => ∫ z, F n z ^ 2 ∂cell) atTop (𝓝 (∫ z, limitValue F z ^ 2 ∂cell)) := by
  obtain ⟨b,hb,he⟩ := h.bound
  apply tendsto_integral_of_dominated_convergence b (fun n => (h.square n).2.1) hb
  · intro n
    filter_upwards [he] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hz n
  · filter_upwards [h.tendsto] with z hz
    exact hz.pow 2

end Diffraction.Continuum

