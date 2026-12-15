import Diffraction.Recovery.ContinuumTrial

/-!
# Cell-centered finite volume lines

Index the internal nodes of a line from zero to `n-1`, with two extra
boundary nodes at the ends. Vertical lines will have zero boundary
weights, so the values of those two extra nodes have no effect.
-/

set_option autoImplicit false
noncomputable section
namespace Diffraction.Volume
open Finset

abbrev Line := ℕ → ℝ
abbrev Sheet := ℕ → ℕ → ℝ

def voltage (n : ℕ) (b : ℝ) (u : Line) (k : ℕ) : ℝ :=
  if k = 0 then 0 else if k = n+1 then b else u (k-1)

def grad (n : ℕ) (b : ℝ) (u : Line) (k : ℕ) :=
  voltage n b u (k+1) - voltage n b u k

def flow (n : ℕ) (b : ℝ) (a u : Line) (k : ℕ) := a k * grad n b u k

def balance (n : ℕ) (b : ℝ) (a u : Line) (i : ℕ) :=
  flow n b a u i - flow n b a u (i+1)

def lineEnergy (n : ℕ) (b : ℝ) (a u : Line) :=
  ∑ k ∈ range (n+1), a k * grad n b u k ^ 2

variable {n i : ℕ} {b c : ℝ} {a u v : Line}

@[simp] theorem first (n : ℕ) (b : ℝ) (u : Line) : voltage n b u 0 = 0 := by
  simp [voltage]

@[simp] theorem last (n : ℕ) (b : ℝ) (u : Line) : voltage n b u (n+1) = b := by
  simp [voltage]

@[simp] theorem internal (hi : i < n) (b : ℝ) (u : Line) :
    voltage n b u (i+1) = u i := by
  simp [voltage,hi.ne]

theorem summation_by_parts (n : ℕ) (b : ℝ) (J u : Line) :
    ∑ k ∈ range (n+1), J k * grad n b u k =
      J n * b + ∑ i ∈ range n, (J i - J (i+1)) * u i := by
  simp only [grad,mul_sub,sum_sub_distrib]
  rw [sum_range_succ, sum_range_succ' (fun k => J k * voltage n b u k)]
  have h (F : ℕ → ℝ) : ∑ i ∈ range n, F i * voltage n b u (i+1) =
      ∑ i ∈ range n, F i * u i :=
    sum_congr rfl fun i hi => by rw [internal (mem_range.mp hi)]
  simp only [h,first,last,mul_zero,add_zero,sub_mul,sum_sub_distrib]
  ring

theorem work (n : ℕ) (b : ℝ) (a u v : Line) :
    ∑ k ∈ range (n+1), flow n b a u k * grad n b v k =
      flow n b a u n * b + ∑ i ∈ range n, balance n b a u i * v i :=
  summation_by_parts _ _ _ _

theorem line_energy_current (n : ℕ) (b : ℝ) (a u : Line) :
    lineEnergy n b a u = flow n b a u n * b +
      ∑ i ∈ range n, balance n b a u i * u i := by
  rw [← work]
  simp only [flow,lineEnergy,sq,mul_assoc]

/-- The second-order error term is nonnegative when all weights are. -/
def remainder (n : ℕ) (b : ℝ) (a u v : Line) : ℝ :=
  ∑ k ∈ range (n+1), a k * (grad n b v k - grad n b u k)^2

theorem tangent (n : ℕ) (b : ℝ) (a u v : Line) :
    remainder n b a u v = lineEnergy n b a v - lineEnergy n b a u -
      2 * ∑ i ∈ range n, balance n b a u i * (v i - u i) := by
  have h : ∑ i ∈ range n, balance n b a u i * (v i - u i) =
      ∑ k ∈ range (n+1), flow n b a u k * (grad n b v k - grad n b u k) := by
    simp only [mul_sub,sum_sub_distrib,work]
    ring
  rw [h,remainder,lineEnergy,lineEnergy, mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  unfold flow
  ring

theorem remainder_nonneg (ha : ∀ k ≤ n, 0 ≤ a k) (b : ℝ) (u v : Line) :
    0 ≤ remainder n b a u v :=
  sum_nonneg fun k hk => mul_nonneg (ha k (Nat.le_of_lt_succ (mem_range.mp hk))) (sq_nonneg _)

theorem line_energy_nonneg (ha : ∀ k ≤ n, 0 ≤ a k) (b : ℝ) (u : Line) :
    0 ≤ lineEnergy n b a u :=
  sum_nonneg fun k hk => mul_nonneg (ha k (Nat.le_of_lt_succ (mem_range.mp hk))) (sq_nonneg _)

theorem telescope (hi : i < n) (b : ℝ) (u : Line) :
    ∑ k ∈ range (i+1), grad n b u k = u i := by
  unfold grad
  rw [sum_range_sub,internal hi,first,sub_zero]

theorem node_poincare (hi : i < n) (b : ℝ) (u v : Line) :
    (v i-u i)^2 ≤ (n:ℝ) *
      ∑ k ∈ range (n+1), (grad n b v k - grad n b u k)^2 := by
  let g := fun k => grad n b v k - grad n b u k
  have hh := sum_mul_sq_le_sq_mul_sq (range (i+1)) (fun _ => (1:ℝ)) g
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,card_range] at hh
  have ht : ∑ k ∈ range (i+1),g k = v i-u i := by
    rw [show g = fun k => grad n b v k - grad n b u k from rfl,
      sum_sub_distrib,telescope hi,telescope hi]
  rw [ht] at hh
  exact hh.trans (mul_le_mul (by exact_mod_cast hi)
    (sum_le_sum_of_subset_of_nonneg (range_mono (by omega : i+1 ≤ n+1))
      (fun _ _ _ => sq_nonneg _)) (sum_nonneg (fun _ _ => sq_nonneg _))
    (Nat.cast_nonneg _))

theorem line_poincare (hc : 0 < c) (ha : ∀ k ≤ n, c ≤ a k) (b : ℝ) (u v : Line) :
    ∑ i ∈ range n, (v i-u i)^2 ≤ (n:ℝ)^2 / c * remainder n b a u v := by
  let g := fun k => (grad n b v k - grad n b u k)^2
  have he : c * (∑ k ∈ range (n+1), g k) ≤ remainder n b a u v := by
    rw [mul_sum]
    exact sum_le_sum fun k hk =>
      mul_le_mul_of_nonneg_right (ha k (Nat.le_of_lt_succ (mem_range.mp hk))) (sq_nonneg _)
  calc
    _ ≤ ∑ _ ∈ range n, (n:ℝ) * ∑ k ∈ range (n+1), g k :=
      sum_le_sum fun i hi => node_poincare (mem_range.mp hi) b u v
    _ = (n:ℝ)^2 / c * (c * ∑ k ∈ range (n+1), g k) := by
      rw [sum_const,card_range,nsmul_eq_mul]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)

end Diffraction.Volume

