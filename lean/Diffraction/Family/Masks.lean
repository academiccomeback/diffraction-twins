import Diffraction.General.Seed
import Diffraction.Repeater

/-! The repeating three-band construction as a pair of Laurent polynomials.
The coefficient formulas identify these polynomials with the boards used
in the connectivity proofs, including both ends of each horizontal run. -/

set_option autoImplicit false
noncomputable section
namespace Diffraction.Family
open General Finset

def comb (s : ℕ) : XY := ∑ j ∈ range s, Xcell^(7*j)
def stack (r : ℕ) : XY := ∑ j ∈ range r, Ycell^j

def A (r s : ℕ) : XY :=
  Repeater.wire Xcell (Ycell^r) (comb s) (Xcell^(7*s)) * stack r
def B (r s : ℕ) : XY :=
  Repeater.gap Xcell (Ycell^r) (comb s) (Xcell^(7*s)) * stack r

theorem homometry (r s : ℕ) : corr (A r s) = corr (B r s) := by
  have hx : Xcell * turn Xcell = 1 := by
    simp only [Xcell, dot_turn, dot_mul, add_neg_cancel, mul_one, dot_zero]
  have hy : Ycell^r * turn (Ycell^r) = 1 := by
    rw [map_pow, ← mul_pow]
    simp only [Ycell, dot_turn, dot_mul, add_neg_cancel, mul_one, dot_zero, one_pow]
  have h := Repeater.equal_power hx hy (comb s) (Xcell^(7*s)) (turn (comb s))
    (turn (Xcell^(7*s))) (stack r) (turn (stack r))
  simpa only [corr, A, B, Repeater.wire, Repeater.gap, Repeater.p,
    map_add, map_mul, map_pow, map_one] using h

/-- The occupancy indicator of a board predicate. -/
def flag (p : Prop) : ℤ := by classical exact if p then 1 else 0

theorem flag_true {p : Prop} (h : p) : flag p = 1 := by simp [flag,h]
theorem flag_false {p : Prop} (h : ¬p) : flag p = 0 := by simp [flag,h]
theorem flag_one {p : Prop} : flag p = 1 ↔ p := by by_cases h : p <;> simp [flag,h]
theorem flag_ne {p : Prop} : flag p ≠ 0 ↔ p := by by_cases h : p <;> simp [flag,h]
theorem flag_congr {p q : Prop} (h : p ↔ q) : flag p = flag q := congrArg flag (propext h)

private theorem flag_add {p q : Prop} (h : ¬ (p ∧ q)) :
    flag p + flag q = flag (p ∨ q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp_all [flag]

theorem Xcell_pow (n : ℕ) : Xcell^n = dot n 0 1 := by
  simp [Xcell, dot]

theorem Ycell_pow (n : ℕ) : Ycell^n = dot 0 n 1 := by
  simp [Ycell, dot]

theorem shift (a b x y : ℤ) (p : XY) :
    atXY (dot a b 1 * p) x y = atXY p (x-a) (y-b) := by
  simp only [dot, atXY, AddMonoidAlgebra.coeff_single_mul_apply, one_mul,
    sub_eq_add_neg, add_comm]

private theorem stack_at (r : ℕ) (x y : ℤ) :
    atXY (stack r) x y = flag (0 ≤ y ∧ y < r ∧ x = 0) := by
  rw [stack, atXY_sum]
  simp only [Ycell_pow, dot_at]
  by_cases h : 0 ≤ y ∧ y < r ∧ x = 0
  · rw [flag_true h, sum_eq_single_of_mem y.toNat (mem_range.mpr (by omega))]
    · rw [if_pos (by omega)]
    · intro j _ hj
      exact if_neg (by omega)
  · rw [flag_false h]
    exact sum_eq_zero (fun j hj => if_neg (by have := mem_range.mp hj; omega))

private def spot (r i : ℕ) := Xcell^i * stack r
private def run (r s i : ℕ) := Xcell^i * (comb s * stack r)

private theorem spot_at (r i : ℕ) (x y : ℤ) :
    atXY (spot r i) x y = flag (0 ≤ y ∧ y < r ∧ x = i) := by
  rw [spot, Xcell_pow, shift, stack_at]
  apply flag_congr
  omega

private theorem run_at (r s i : ℕ) (x y : ℤ) :
    atXY (run r s i) x y =
      flag (0 ≤ y ∧ y < r ∧ i ≤ x ∧ x < i + 7*(s:ℤ) ∧ (x-i)%7 = 0) := by
  rw [run, comb, sum_mul, mul_sum, atXY_sum]
  simp only [← mul_assoc, ← pow_add]
  change (∑ j ∈ range s, atXY (spot r (i+7*j)) x y) = _
  simp only [spot_at]
  by_cases h : 0 ≤ y ∧ y < r ∧ i ≤ x ∧ x < i + 7*(s:ℤ) ∧ (x-i)%7 = 0
  · rw [flag_true h, sum_eq_single_of_mem ((x-i)/7).toNat (mem_range.mpr (by omega))]
    · exact flag_true (by omega)
    · intro j _ hj
      exact flag_false (by omega)
  · rw [flag_false h]
    exact sum_eq_zero (fun j hj => flag_false (by have := mem_range.mp hj; omega))

private def topA (r s : ℕ) := run r (s+1) 0 + run r (s+1) 1 + run r s 4
private def midA (r s : ℕ) :=
  spot r 0 + run r (s+1) 1 + run r (s+1) 2 + run r (s+1) 3 + run r (s+1) 4 +
    run r s 5 + run r s 6 + run r s 7
private def botA (r s : ℕ) := spot r 1 + spot r 3 + run r s 7 + run r s 9
private def topB (r s : ℕ) :=
  run r (s+1) 0 + run r (s+1) 1 + run r (s+1) 2 + run r (s+1) 3 + run r s 4 + run r s 6
private def midB (r s : ℕ) :=
  spot r 0 + spot r 2 + run r (s+1) 3 + run r (s+1) 4 + run r s 6 + run r s 7 + run r s 8
private def botB (r s : ℕ) := spot r 3 + run r s 9

private theorem comb_succ (s : ℕ) : comb (s+1) = comb s + Xcell^(7*s) :=
  sum_range_succ _ _

private theorem bands_A (r s : ℕ) :
    A r s = topA r s + Ycell^r * midA r s + Ycell^(r+r) * botA r s := by
  simp only [A, Repeater.wire, Repeater.p, topA, midA, botA, run, spot, comb_succ, pow_add]
  ring

private theorem bands_B (r s : ℕ) :
    B r s = topB r s + Ycell^r * midB r s + Ycell^(r+r) * botB r s := by
  simp only [B, Repeater.gap, topB, midB, botB, run, spot, comb_succ, pow_add]
  ring

private theorem topA_at (r s : ℕ) (x y : ℤ) :
    atXY (topA r s) x y = flag (0 ≤ y ∧ y < r ∧ 0 ≤ x ∧ x < 7*(s:ℤ)+2 ∧
      (x%7 = 0 ∨ x%7 = 1 ∨ x%7 = 4)) := by
  simp (disch := omega) only [topA, atXY_add, run_at, flag_add]
  apply flag_congr
  omega


private theorem midA_at (r s : ℕ) (x y : ℤ) :
    atXY (midA r s) x y = flag (0 ≤ y ∧ y < r ∧ 0 ≤ x ∧ x < 7*(s:ℤ)+5) := by
  simp (disch := omega) only [midA, atXY_add, run_at, spot_at, flag_add]
  apply flag_congr
  omega

private theorem botA_at (r s : ℕ) (x y : ℤ) :
    atXY (botA r s) x y = flag (0 ≤ y ∧ y < r ∧
      (x = 1 ∨ x = 3 ∨ (7 ≤ x ∧ x ≤ 7*(s:ℤ)+2 ∧ (x%7 = 0 ∨ x%7 = 2)))) := by
  simp (disch := omega) only [botA, atXY_add, run_at, spot_at, flag_add]
  apply flag_congr
  omega

private theorem topB_at (r s : ℕ) (x y : ℤ) :
    atXY (topB r s) x y = flag (0 ≤ y ∧ y < r ∧ 0 ≤ x ∧ x < 7*(s:ℤ)+4 ∧ x%7 ≠ 5) := by
  simp (disch := omega) only [topB, atXY_add, run_at, flag_add]
  apply flag_congr
  omega

private theorem midB_at (r s : ℕ) (x y : ℤ) :
    atXY (midB r s) x y = flag (0 ≤ y ∧ y < r ∧ 0 ≤ x ∧ x < 7*(s:ℤ)+5 ∧
      (x = 0 ∨ x = 2 ∨ x%7 = 3 ∨ x%7 = 4 ∨
        (6 ≤ x ∧ x ≤ 7*(s:ℤ)+1 ∧ (x%7 = 0 ∨ x%7 = 1 ∨ x%7 = 6)))) := by
  simp (disch := omega) only [midB, atXY_add, run_at, spot_at, flag_add]
  apply flag_congr
  omega

private theorem botB_at (r s : ℕ) (x y : ℤ) :
    atXY (botB r s) x y = flag (0 ≤ y ∧ y < r ∧
      (x = 3 ∨ (9 ≤ x ∧ x ≤ 7*(s:ℤ)+2 ∧ x%7 = 2))) := by
  simp (disch := omega) only [botB, atXY_add, run_at, spot_at, flag_add]
  apply flag_congr
  omega

theorem A_at (r s : ℕ) (x y : ℤ) :
    atXY (A r s) x y = flag (0 ≤ x ∧ 0 ≤ y ∧ Repeater.live r s x.toNat y.toNat) := by
  rw [bands_A]
  simp (disch := omega) only [atXY_add, Ycell_pow, shift, topA_at, midA_at, botA_at, flag_add]
  apply flag_congr
  unfold Repeater.live
  omega

theorem B_at (r s : ℕ) (x y : ℤ) :
    atXY (B r s) x y = flag (0 ≤ x ∧ 0 ≤ y ∧ Repeater.dead r s x.toNat y.toNat) := by
  rw [bands_B]
  simp (disch := omega) only [atXY_add, Ycell_pow, shift, topB_at, midB_at, botB_at, flag_add]
  apply flag_congr
  unfold Repeater.dead
  omega

def occupied (p : XY) : Barrier.Board := fun x y => atXY p x y = 1

theorem board_A (r s : ℕ) : occupied (A r s) = Repeater.live r s := by
  funext x y
  simp [occupied, A_at, flag_one]

theorem board_B (r s : ℕ) : occupied (B r s) = Repeater.dead r s := by
  funext x y
  simp [occupied, B_at, flag_one]

theorem binary_A (r s : ℕ) : Binary (A r s) := by
  intro x y
  rw [A_at]
  unfold flag
  split <;> simp

theorem binary_B (r s : ℕ) : Binary (B r s) := by
  intro x y
  rw [B_at]
  unfold flag
  split <;> simp

theorem box_A (r s : ℕ) : InBox (7*s+5) (3*r) (A r s) := by
  intro x y h
  rw [A_at, flag_ne] at h
  unfold Repeater.live at h
  omega

theorem box_B (r s : ℕ) : InBox (7*s+5) (3*r) (B r s) := by
  intro x y h
  rw [B_at, flag_ne] at h
  unfold Repeater.dead at h
  omega

theorem contacts (r s : ℕ) (x y : ℤ) (hx : x = 0 ∨ x = 7*(s:ℤ)+4) :
    atXY (A r s) x y = atXY (B r s) x y := by
  rw [A_at,B_at]
  apply flag_congr
  have h := Repeater.contacts r s y.toNat
  rcases hx with rfl | rfl
  · simp [h.1]
  · rw [show (7*(s:ℤ)+4).toNat = 7*s+4 by omega, h.2]

end Diffraction.Family
