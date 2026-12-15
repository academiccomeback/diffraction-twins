import Diffraction.Recovery.Poisson

/-!
# Tail bounds from the count recurrence

Work at an arbitrary positive scale, so computational certificates can
normalize at the mode. On each side of the mode the recurrence gives a
telescoping bound. It holds for every choice of wrong-class intervals.
-/

set_option autoImplicit false
noncomputable section
namespace Diffraction.Recovery.Shot
open Finset

structure Law (m : ℕ) (f : ℕ → ℝ) : Prop where
  nonneg : ∀ n, 0 ≤ f n
  step : ∀ n : ℕ, ((n:ℝ)+1)*f (n+1) = m*f n

variable {f : ℕ → ℝ} {m n k : ℕ} {S : ℝ} {p : ℕ → Bool}

theorem Law.low (h : Law m f) (p : ℕ → Bool) (hk : k < m) :
    ∑ i ∈ range k, restrict p f i ≤ m*f k := by
  induction k with
  | zero => simp only [sum_range_zero]; exact mul_nonneg (Nat.cast_nonneg _) (h.nonneg _)
  | succ k ih =>
    rw [sum_range_succ]
    have r : (k:ℝ)+1+1 ≤ m := by exact_mod_cast hk
    have a := mul_le_mul_of_nonneg_right r (h.nonneg (k+1))
    have b : f k ≤ f (k+1) := by
      apply (mul_le_mul_iff_right₀ (show 0 < (m:ℝ) by exact_mod_cast (show 0 < m by omega))).mp
      rw [← h.step k]
      exact mul_le_mul_of_nonneg_right (by linarith) (h.nonneg _)
    linarith [h.step k, ih (by omega), (restrict_bounds h.nonneg p k).2]

theorem Law.high_finite (h : Law m f) (p : ℕ → Bool) (hk : m ≤ k) (hn : k ≤ n) :
    ∑ i ∈ range (n+1), restrict p f i + m*f n ≤
    ∑ i ∈ range (k+1), restrict p f i + m*f k := by
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    rw [sum_range_succ _ (n+1)]
    have r : (m:ℝ) ≤ n := by exact_mod_cast (hk.trans hn)
    have a := mul_le_mul_of_nonneg_right r (h.nonneg (n+1))
    linarith [h.step n,(restrict_bounds h.nonneg p (n+1)).2]

theorem Law.high (h : Law m f) (hk : m ≤ k) (hs : HasSum (restrict p f) S) :
    S ≤ ∑ i ∈ range (k+1), restrict p f i + m*f k := by
  apply le_of_tendsto hs.tendsto_sum_nat
  exact (Filter.eventually_ge_atTop (k+1)).mono fun n hn => by
    have e := h.high_finite p hk (n := n-1) (by omega)
    rw [show n-1+1=n by omega] at e
    exact (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (h.nonneg _))).trans e

inductive Dir where
  | down
  | up
  deriving DecidableEq

namespace Dir

def idx (d : Dir) (m n : ℕ) : ℕ :=
  match d with
  | .down => m-n
  | .up => m+n

def side (d : Dir) (m n : ℕ) (f : ℕ → ℝ) := ∑ i ∈ range n, f (d.idx m (i+1))

theorem side_succ (d : Dir) (m n : ℕ) (f : ℕ → ℝ) :
    side d m (n+1) f = side d m n f + f (d.idx m (n+1)) := by
  rw [side,side,sum_range_succ]

end Dir

def window (m n : ℕ) (f : ℕ → ℝ) := f m + Dir.down.side m n f + Dir.up.side m n f

theorem parts (hn : n ≤ m) (f : ℕ → ℝ) :
    ∑ i ∈ range (m+n+1), f i =
    ∑ i ∈ range (m-n), f i + window m n f := by
  induction n with
  | zero => simp [window,Dir.side,sum_range_succ]
  | succ n ih =>
    have e := ih (by omega)
    rw [show m-n=m-(n+1)+1 by omega,sum_range_succ f (m-(n+1))] at e
    rw [show m+(n+1)=m+n+1 by omega,sum_range_succ f (m+n+1),e]
    simp only [window,Dir.side_succ,Dir.idx,Nat.add_assoc]
    ring

theorem Law.bound (h : Law m f) (hn : n ≤ m) (hn' : 0 < n) (hs : HasSum (restrict p f) S) :
    window m n (restrict p f) ≤ S ∧
    S ≤ window m n (restrict p f) + m*(f (m-n) + f (m+n)) := by
  have hy := h.high (Nat.le_add_right m n) hs
  have hx := h.low p (k := m-n) (by omega)
  have hz := hs.summable.sum_le_tsum (range (m+n+1))
    (fun i _ => (restrict_bounds h.nonneg p i).1)
  rw [hs.tsum_eq,parts hn] at hz
  rw [parts hn] at hy
  have hnn : 0 ≤ ∑ i ∈ range (m-n), restrict p f i :=
    sum_nonneg (fun i _ => (restrict_bounds h.nonneg p i).1)
  constructor <;> linarith

end Diffraction.Recovery.Shot

