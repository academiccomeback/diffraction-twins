import Diffraction.Enumeration.MatrixProof
import Diffraction.Enumeration.Counters

/-! Correctness of the packed counters at any assignment index. -/
set_option autoImplicit false
namespace Diffraction.Enumeration.Matrix

def countAt (i : ℕ) (xs : List ℕ) : ℕ := (xs.map (fun x => (x.testBit i).toNat)).sum

@[simp] theorem countAt_nil (i : ℕ) : countAt i [] = 0 := rfl

@[simp] theorem countAt_cons (i x : ℕ) (xs : List ℕ) :
    countAt i (x :: xs) = (x.testBit i).toNat + countAt i xs := by simp [countAt]

theorem unionBits_bit (i : ℕ) (xs : List ℕ) :
    (unionBits xs).testBit i = true ↔ ∃ x ∈ xs, x.testBit i = true := by
  induction xs with
  | nil => simp [unionBits]
  | cons x xs ih => simp [unionBits,ih]

theorem interBits_bit (i base : ℕ) (xs : List ℕ) :
    (interBits base xs).testBit i = true ↔
      base.testBit i = true ∧ ∀ x ∈ xs, x.testBit i = true := by
  induction xs with
  | nil => simp [interBits]
  | cons x xs ih => simp [interBits,ih,and_left_comm]

theorem seenTwice_bit (i p : ℕ) (xs : List ℕ) :
    (seenTwice p xs).testBit i = true ↔ 2 ≤ (p.testBit i).toNat + countAt i xs := by
  induction xs generalizing p with
  | nil => cases p.testBit i <;> simp [seenTwice]
  | cons x xs ih =>
    simp only [seenTwice,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true,
      ih,countAt_cons]
    cases p.testBit i <;> cases x.testBit i <;> simp
    omega

private theorem half (a b : Bool) :
    a.toNat + b.toNat = (a ^^ b).toNat + 2 * (a && b).toNat := by
  cases a <;> cases b <;> decide

private theorem full (a b c : Bool) :
    a.toNat + b.toNat + c.toNat =
      (a ^^ b ^^ c).toNat + 2 * ((a && b) || ((a ^^ b) && c)).toNat := by
  cases a <;> cases b <;> cases c <;> decide

theorem countAt_accum (i p : ℕ) (xs : List ℕ) :
    (p.testBit i).toNat + countAt i xs =
      ((accum p xs).1.testBit i).toNat + 2 * countAt i (accum p xs).2 := by
  induction xs using List.twoStepInduction generalizing p with
  | nil => simp [accum]
  | singleton x => simp [accum,half]
  | cons_cons x y xs ih =>
    have a := full (p.testBit i) (x.testBit i) (y.testBit i)
    have b := ih (p ^^^ x ^^^ y)
    simp only [Nat.testBit_xor] at b
    simp only [accum,countAt_cons,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor]
    omega

theorem countAt_down (i : ℕ) (xs : List ℕ) :
    countAt i xs = ((down xs).1.testBit i).toNat + 2 * countAt i (down xs).2 := by
  cases xs with
  | nil => simp [down]
  | cons x xs => rw [countAt_cons,down,countAt_accum i x xs]

theorem differ_bit {xs ys : List ℕ} {i : ℕ} (h : countAt i xs = countAt i ys) (k : ℕ) :
    (differ k xs ys).testBit i = false := by
  induction k generalizing xs ys with
  | zero => simp [differ]
  | succ k ih =>
    have e := countAt_down i xs
    have d := countAt_down i ys
    have eq : (down xs).1.testBit i = (down ys).1.testBit i ∧
        countAt i (down xs).2 = countAt i (down ys).2 := by
      cases h₁ : (down xs).1.testBit i <;> cases h₂ : (down ys).1.testBit i <;>
        simp [h₁,h₂] at e d ⊢ <;> omega
    rw [differ]
    split
    · simp
    · simp [eq.1,ih eq.2]

end Diffraction.Enumeration.Matrix
