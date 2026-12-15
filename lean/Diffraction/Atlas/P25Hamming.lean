import Diffraction.Atlas.P25Factor

/-! Hamming pruning in a partial truth table. Every known discrepancy
costs one edit. Four stages of a carry-save counter suffice for the
budgets up to fifteen, with missing pixels costing zero. -/
set_option autoImplicit false
namespace Diffraction.Atlas.P25
open Routing Enumeration Enumeration.Manifest Enumeration.Grid Enumeration.Matrix

def misses (a : Image) (m live : ℕ) : ℕ → List ℕ
  | 0 => []
  | i+1 =>
    let rest := misses a m live i
    match peek a i with
    | none => rest
    | some c => (if m.testBit i then live ^^^ c else c) :: rest

def carry : ℕ → List ℕ → ℕ
  | 0, xs => unionBits xs
  | j+1, xs => carry j (down xs).2

def excess (n k : ℕ) (a : Image) (m live : ℕ) : ℕ :=
  if k < 16 then carry 4 (List.replicate (15-k) live ++ misses a m live n) else 0

noncomputable section
variable {s : Shape} {k n m r live : ℕ} {A : Routing.Mask Axis} {a : Image}

theorem misses_le (ha : A ⊆ box (dims s)) (known : Shows s r a A)
    (h : live.testBit r = true) (m : ℕ) (hn : n ≤ s.volume) :
    countAt r (misses a m live n) ≤ mass n (m ^^^ encode s A) := by
  induction n with
  | zero => simp [misses,mass,total]
  | succ i ih =>
    have prev := ih (by omega)
    rw [misses,mass,total]
    split
    · exact prev.trans (Nat.le_add_right _ _)
    · next c eq =>
      have e : c.testBit r = (encode s A).testBit i :=
        Bool.eq_iff_iff.mpr ((known hn eq).trans (bit_encode ha i).symm)
      rw [countAt_cons,add_comm]
      refine Nat.add_le_add prev (le_of_eq ?_)
      rw [Nat.and_one_is_mod,Nat.shiftRight_eq_div_pow,← Nat.toNat_testBit,
        Nat.testBit_xor]
      cases hm : m.testBit i <;> simp [h,e]

theorem carry_pass (j : ℕ) (xs : List ℕ) (h : countAt r xs < 2^j) :
    (carry j xs).testBit r = false := by
  induction j generalizing xs with
  | zero =>
    induction xs with
    | nil => simp [carry,unionBits]
    | cons a xs ih =>
      rw [countAt_cons] at h
      have hz : a.testBit r = false := by
        cases e : a.testBit r <;> simp [e] at h ⊢
      have il := ih (by omega)
      simp only [carry] at il ⊢
      simp [unionBits,hz,il]
  | succ j ih =>
    rw [carry]
    apply ih
    rw [pow_succ] at h
    have := countAt_down r xs
    omega

theorem excess_pass (ha : A ⊆ box (dims s)) (known : Shows s r a A)
    (h : live.testBit r = true) (budget : distance (pixels s m) A ≤ k) :
    (excess s.volume k a m live).testBit r = false := by
  rw [excess]
  split
  · have low := misses_le ha known h m (le_refl _)
    rw [← distance_eq,pixels_encode ha] at low
    apply carry_pass
    have pad (xs : List ℕ) (j : ℕ) :
        countAt r (List.replicate j live ++ xs) = j + countAt r xs := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [List.replicate_succ,List.cons_append,countAt_cons,h,ih]
        simp only [Bool.toNat_true]
        omega
    rw [pad]
    omega
  · simp

end
end Diffraction.Atlas.P25
