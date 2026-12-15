import Diffraction.Atlas.Case82.Projection

/-!
# The integer signatures used by the search

The x direction uses radix 2²⁸. There is no carry in the first three
digits of the product. These are the transverse projections of the
correlations at lags of length five, four and three along x.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Diffraction.Atlas.Case82
open Finset Routing
open Enumeration.Grid

def Six.word (p : Six) (r : ℕ → ℕ) :=
  p.rim.a + X*(p.mid.a + X*(p.core.a + X*(r p.core.b + X*(r p.mid.b + X*r p.rim.b))))

def Six.signature (p : Six) (r : ℕ → ℕ) := p.word r * p.swap.word r

theorem word_eq (p : Six) (r : ℕ → ℕ) :
    p.word r = ∑ x ∈ range 6, X^x * p.col r x := by
  norm_num [sum_range_succ,Six.col,Six.word]
  ring

theorem profile_column (p : Six) {x : ℕ} (hx : x < 6) :
    p.profile.col id x = mass 12 (p.col flip x) := by
  rcases six hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Six.col,Six.profile,pops,flip_mass]

theorem profile_swap (p : Six) : p.profile.swap = p.swap.profile := rfl

theorem profiles_equal {m n : ℕ} (e : Homometric (pixels shape m) (pixels shape n)) :
    (boardOf m).profile.signature id = (boardOf n).profile.signature id := by
  have h (w : ℕ) :
      total (fun i => if w.testBit i then incoming 1 i else 0) 72 *
        total (fun i => if w.testBit i then outgoing 1 i else 0) 72 =
      (boardOf w).profile.signature id := by
    rw [Six.signature,profile_swap,left,right,word_eq,word_eq]
    refine congrArg₂ Nat.mul ?_ ?_
    · refine sum_congr rfl fun x hx => ?_
      rw [fold_one,profile_column _ (mem_range.mp hx),columns _ (mem_range.mp hx)]
    refine sum_congr rfl fun x hx => ?_
    rw [fold_one,profile_column _ (mem_range.mp hx),back_columns _ (mem_range.mp hx)]
  rw [← h,← h,projected 1 e]

theorem signatures_equal {m n : ℕ} (e : Homometric (pixels shape m) (pixels shape n)) :
    (boardOf m).signature flip = (boardOf n).signature flip := by
  have h (w : ℕ) :
      total (fun i => if w.testBit i then incoming 2 i else 0) 72 *
        total (fun i => if w.testBit i then outgoing 2 i else 0) 72 =
      (boardOf w).signature flip := by
    rw [Six.signature,left,right,word_eq,word_eq]
    refine congrArg₂ Nat.mul ?_ ?_
    · refine sum_congr rfl fun x hx => ?_
      rw [fold_two (strip_lt _ _),columns _ (mem_range.mp hx)]
    refine sum_congr rfl fun x hx => ?_
    rw [fold_two (flip_lt _),back_columns _ (mem_range.mp hx)]
  rw [← h,← h,projected 2 e]

def second (x : Duo) := Key.linear x.b x.a 0
def third (x y : Duo) := Key.linear x.b x.a (y.a*y.b)

theorem second_safe {x : Duo} (hx : x.Small) : (second x).Safe :=
  Key.linear_safe hx.2 hx.1 (Nat.zero_le _)

theorem third_safe {x y : Duo} (hx : x.Small) (hy : y.Small) : (third x y).Safe :=
  Key.linear_safe hx.2 hx.1 (Nat.mul_le_mul hy.1.le hy.2.le)

private theorem expansion (p : Six) (r : ℕ → ℕ) :
    ∃ k : ℕ, p.signature r = Key.product.eval p.rim + X*((second p.rim).eval p.mid +
      X*((third p.rim p.mid).eval p.core + X*k)) := by
  let x := r p.core.b + X*(r p.mid.b + X*r p.rim.b)
  let y := r p.core.a + X*(r p.mid.a + X*r p.rim.a)
  refine ⟨p.rim.a*y + p.rim.b*x + p.mid.a*(p.core.b+X*y) +
    (p.core.a+X*x)*(p.mid.b+X*(p.core.b+X*y)),?_⟩
  change (p.rim.a + X*(p.mid.a + X*(p.core.a + X*x))) *
    (p.rim.b + X*(p.mid.b + X*(p.core.b + X*y))) = _
  simp only [second,third,Key.eval]
  ring

private theorem no_carry {p : Six} (h : p.Small) :
    Key.product.eval p.rim < X ∧ (second p.rim).eval p.mid < X ∧
    (third p.rim p.mid).eval p.core < X := by
  have u : 4096*4096 + 4096*4096 + 4096*4096 < X := by decide
  obtain ⟨ha,hb,hc⟩ := h
  have mul (a b : ℕ) (ha : a < 4096) (hb : b < 4096) : a*b ≤ 4096*4096 :=
    Nat.mul_le_mul ha.le hb.le
  simp only [second,third,Key.eval]
  have r := mul _ _ ha.1 ha.2
  have s := mul _ _ ha.2 hb.1
  have t := mul _ _ ha.1 hb.2
  have v := mul _ _ ha.2 hc.1
  have w := mul _ _ ha.1 hc.2
  have y := mul _ _ hb.1 hb.2
  omega

theorem peel {p q : Six} {r : ℕ → ℕ} (hp : p.Small) (hq : q.Small)
    (e : p.signature r = q.signature r) :
    Key.product.eval p.rim = Key.product.eval q.rim ∧
    (second p.rim).eval p.mid = (second q.rim).eval q.mid ∧
    (third p.rim p.mid).eval p.core = (third q.rim q.mid).eval q.core := by
  obtain ⟨i,hi⟩ := expansion p r
  obtain ⟨j,hj⟩ := expansion q r
  have b := no_carry hp
  have c := no_carry hq
  rw [hi,hj] at e
  simp only [X,show (2:ℕ)^28 = 268435456 by decide] at b c e
  omega

end Diffraction.Atlas.Case82

