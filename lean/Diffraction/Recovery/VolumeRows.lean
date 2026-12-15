import Diffraction.Recovery.VolumeCheck
import Diffraction.Recovery.VolumeModel

/-!
# Reconstructing one field from a tree of checked row strips

There are two shared rows at each interface. This matters because the
residual at an interior node uses neighboring rows in both directions.
-/

set_option autoImplicit false
noncomputable section
namespace Diffraction.Volume.Check
open Finset

def digit (x n i : ℕ) : ℕ := (x / base^(n-(i+1)))%base

def left (x n i : ℕ) := if i=0 then 0 else digit x n (i-1)
def right (x n i r : ℕ) := if i+1=n then r else digit x n (i+1)

theorem digit_last (x n : ℕ) : digit x (n+1) n = x%base := by simp [digit]

theorem digit_prev {i n : ℕ} (hi : i < n) (x : ℕ) :
    digit x (n+1) i = digit (x/base) n i := by
  rw [digit,digit,Nat.div_div_eq_div_mul,
    show n+1-(i+1) = 1+(n-(i+1)) by omega,pow_add,pow_one]

theorem left_prev {i n : ℕ} (hi : i < n) (x : ℕ) :
    left x (n+1) i = left (x/base) n i := by
  simp only [left,digit_prev (show i-1 < n by omega) x]

theorem left_last (x n : ℕ) :
    left x (n+1) n = if n == 0 then 0 else x/base%base := by
  cases n with
  | zero => simp [left]
  | succ n =>
    simp only [left,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,
      digit_prev (Nat.lt_succ_self n),digit_last]
    simp

theorem right_prev {i n : ℕ} (hi : i < n) (x r : ℕ) :
    right x (n+1) i r = right (x/base) n i (x%base) := by
  rw [right,right,if_neg (by omega : i+1 ≠ n+1)]
  rcases (show i+1 ≤ n from hi).eq_or_lt with he | he
  · rw [he,if_pos rfl,digit_last]
  rw [if_neg he.ne,digit_prev he]

theorem row_sum (t : Design) (b : Bool) (j n p x q r : ℕ) :
    t.row b j n p x q r =
      ∑ i ∈ range n, t.node b i j (left x n i) (digit x n i) (right x n i r)
        (digit p n i) (digit q n i) := by
  induction n generalizing p x q r with
  | zero => simp [Design.row]
  | succ n ih =>
    rw [Design.row,sum_range_succ,ih,add_comm]
    congr 1
    · apply sum_congr rfl
      intro i hi
      have hl := mem_range.mp hi
      rw [left_prev hl,right_prev hl,digit_prev hl,digit_prev hl,digit_prev hl]
    · simp only [left_last,digit_last,right,if_true]

theorem Strip.interpret {t : Design} {a b p x q y e s : ℕ}
    (hs : Strip t a b p x q y e s) :
    a < b ∧ ∃ f : ℕ → ℕ, f a = p ∧ f (a+1) = x ∧ f b = q ∧ f (b+1) = y ∧
      ∀ r : Bool, (if r then s else e) =
        ∑ j ∈ Ico a b, t.total r j (f j) (f (j+1)) (f (j+2)) := by
  induction hs with
  | @leaf j p x q e s he hr =>
    refine ⟨Nat.lt_succ_self _,fun i => if i=j then p else if i=j+1 then x else q,
      by simp,by simp,by simp,by simp; omega,?_⟩
    intro r
    cases r <;> simp [Nat.Ico_succ_singleton,he,hr]
  | @join a b c p x q y s z e r h k _ _ hl hr =>
    obtain ⟨hab,f,fa,fa',fb,fb',ef⟩ := hl
    obtain ⟨hbc,g,gb,gb',gc,gc',eg⟩ := hr
    let u i := if i < b then f i else g i
    have uf (i : ℕ) (hi : i ≤ b+1) : u i = f i := by
      by_cases h : i < b
      · exact if_pos h
      rcases (show i = b ∨ i = b+1 by omega) with rfl | rfl <;>
        simp [u,fb,fb',gb,gb']
    have ug (i : ℕ) (hi : b ≤ i) : u i = g i := if_neg (not_lt.mpr hi)
    refine ⟨hab.trans hbc,u,(uf _ (by omega)).trans fa,(uf _ (by omega)).trans fa',
      (ug _ hbc.le).trans gc,(ug _ (by omega)).trans gc',?_⟩
    intro v
    have split : (if v then r+k else e+h) = (if v then r else e) + (if v then k else h) := by
      cases v <;> rfl
    rw [split,ef,eg,← sum_Ico_consecutive _ hab.le hbc.le]
    congr 1
    · apply sum_congr rfl
      intro i hi
      obtain ⟨_,hi⟩ := mem_Ico.mp hi
      rw [uf i (by omega),uf (i+1) (by omega),uf (i+2) (by omega)]
    · apply sum_congr rfl
      intro i hi
      obtain ⟨hi,_⟩ := mem_Ico.mp hi
      rw [ug i hi,ug (i+1) (by omega),ug (i+2) (by omega)]

end Diffraction.Volume.Check

