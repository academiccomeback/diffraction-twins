import Diffraction.Optics.Quota

set_option autoImplicit false
noncomputable section
namespace Diffraction.Optics
open Atlas
open Finset Routing

open Enumeration Enumeration.Manifest Enumeration.Grid


/-! Enumerating the multiplier from least to most significant bit.
Both edit budgets refer to actual unprojected binary layers. -/

variable {f : Consumer} {r s x y i k l n t top : ℕ}

theorem low_value (h : t < 2^i) : low i t = t := by
  rw [low,bit_eq,Nat.mod_eq_of_lt h]

theorem choices (i t : ℕ) :
    low (i+1) t = low i t ∨ low (i+1) t = low i t + bit i := by
  rw [low,low,bit_eq,bit_eq,pow_succ,Nat.mod_mul]
  rcases Nat.mod_two_eq_zero_or_one (t/2^i) with e|e <;> simp [e]

theorem seek_ok {i k l n : ℕ}
    (ht : t < 2^(i+n)) (h : t ≤ top)
    (e : r*t < 2^(i+n)) (g : s*t < 2^(i+n))
    (hx : x < 2^(i+n)) (hy : y < 2^(i+n))
    (a : wt (i+n) (r*t) x ≤ wt i (r*t) x + k)
    (b : wt (i+n) (s*t) y ≤ wt i (s*t) y + l)
    (ok : seek f r s x y top n i (low i t) k l = true) :
    f (r*t) (s*t) = true := by
  match n with
  | 0 => rw [Nat.add_zero] at ht; rw [seek,low_value ht] at ok;exact ok
  | n+1 =>
    rw [seek] at ok
    by_cases last : top < bit i
    · have p := h.trans_lt last
      rw [bit_eq] at p
      rw [if_pos last,low_value p] at ok
      have a' := within e hx a
      have b' := within g hy b
      simpa only [a',b',Bool.not_true,Bool.false_or] using ok
    rw [if_neg last] at ok
    let go := fun z =>
      let u := (((r*z) ^^^ x) >>> i) &&& 1
      let v := (((s*z) ^^^ y) >>> i) &&& 1
      u > k || v > l || seek f r s x y top n (i+1) z (k-u) (l-v)
    have branch : go (low (i+1) t) = true := by
      change (go (low i t) && (decide (low i t + bit i > top) ||
          go (low i t + bit i))) = true at ok
      rw [Bool.and_eq_true] at ok
      have rightChoice := ok.2
      rw [Bool.or_eq_true,decide_eq_true_eq] at rightChoice
      rcases choices i t with left | right
      · rw [left]; exact ok.1
      have p : low (i+1) t ≤ top := (Nat.mod_le _ _).trans h
      rw [right] at p ⊢
      exact rightChoice.resolve_left (not_lt.mpr p)
    have eq : i+(n+1) = i+1+n := by omega
    rw [eq] at ht e g hx hy a b
    obtain ⟨pa,aa⟩ := payment a
    obtain ⟨pb,bb⟩ := payment b
    simp only [go,edit_digit,gt_iff_lt,not_lt.mpr pa,not_lt.mpr pb,decide_false,
      Bool.false_or] at branch
    exact seek_ok ht h e g hx hy aa bb branch
termination_by n

end Diffraction.Optics
