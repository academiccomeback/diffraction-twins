import Diffraction.Family.Profile
import Diffraction.Family.Ranges

/-! A binary factorization of the three-row pair. The mirror operation
reverses every row, so one orientation of each sparse polynomial suffices. -/

set_option autoImplicit false
noncomputable section
namespace Diffraction.Family.Packed
open Polynomial Finset

def weight (p : F) : ℕ := p.support.card

@[simp] theorem weight_reflect (p : F) (d : ℕ) : weight (reflect d p) = weight p := by
  rw [weight, weight, reflect_support, card_image_of_injective _ (revAt d).injective]

theorem bar_reflect {w d : ℕ} (h : w = d+1) : reflect d (bar w) = bar w := by
  ext i
  rw [coeff_reflect, bar_coeff, bar_coeff]
  by_cases hi : i ≤ d
  · rw [revAt_le hi, if_pos (by omega), if_pos (by omega)]
  · rw [revAt_eq_self_of_lt (by omega)]

structure State where
  d : ℕ
  e : ℕ
  u : F
  v : F
  x : F
  y : F

namespace State
def A (s : State) := s.x*s.y
def C (s : State) := (s.x+s.u)*(s.y+s.v)
def B (s : State) := s.x*reflect s.e (s.y+s.v)
def E (s : State) := (s.x+s.u)*reflect s.e s.y
def M (s : State) := s.x*reflect s.e s.y + (s.x+s.u)*reflect s.e (s.y+s.v)
def P (s : State) := s.u*s.v
def T (s : State) := s.u*reflect s.e s.v
def rows (s : State) : Rows := ⟨code s.A,code s.C,code s.B,code s.M,code s.E⟩

def rev (s : State) : State :=
  ⟨s.d,s.e,reflect s.d s.u,reflect s.e s.v,reflect s.d s.x,reflect s.e s.y⟩

structure Fits (s : State) (w g t : ℕ) : Prop where
  width : w = s.d + s.e + 1
  hu : s.u.natDegree ≤ s.d
  hv : s.v.natDegree ≤ s.e
  hx : s.x.natDegree ≤ s.d
  hy : s.y.natDegree ≤ s.e
  endpoints : s.v.coeff 0 = s.v.coeff s.e
  full : s.x*s.v+s.u*s.y = bar w
  oddP : weight s.P = 4*g+t
  oddT : weight s.T = t
  product : weight s.A * weight s.C = weight s.B * weight s.E
  outer : weight s.B + weight s.E = w
  mid : weight s.M = weight s.A + weight s.C
  profile : Profile w g t (weight s.A) (weight s.C)

namespace Fits
variable {s : State} {w g t : ℕ} (h : s.Fits w g t)
include h

theorem hx' : (s.x+s.u).natDegree ≤ s.d := (natDegree_add_le _ _).trans (max_le h.hx h.hu)
theorem hy' : (s.y+s.v).natDegree ≤ s.e := (natDegree_add_le _ _).trans (max_le h.hy h.hv)

theorem bound : s.d+s.e ≤ 81 := by
  have := h.profile.gsmall
  have := h.profile.whigh
  have := h.width
  omega

theorem revA : s.rev.A = reflect (s.d+s.e) s.A := (reflect_mul _ _ h.hx h.hy).symm
theorem revC : s.rev.C = reflect (s.d+s.e) s.C := by
  rw [C, C, reflect_mul _ _ h.hx' h.hy', reflect_add, reflect_add]
  rfl

theorem revB : s.rev.B = reflect (s.d+s.e) s.B := by
  rw [B, B, reflect_mul _ _ h.hx (reflect_le h.hy'), reflect_reflect]
  simp only [rev, ← reflect_add, reflect_reflect]

theorem revE : s.rev.E = reflect (s.d+s.e) s.E := by
  rw [E, E, reflect_mul _ _ h.hx' (reflect_le h.hy), reflect_reflect]
  simp only [rev, ← reflect_add, reflect_reflect]

theorem revM : s.rev.M = reflect (s.d+s.e) s.M := by
  rw [M, M, reflect_add _ _ (s.d+s.e), reflect_mul _ _ h.hx (reflect_le h.hy),
    reflect_mul _ _ h.hx' (reflect_le h.hy')]
  simp only [rev, ← reflect_add, reflect_reflect]

theorem revP : s.rev.P = reflect (s.d+s.e) s.P := (reflect_mul _ _ h.hu h.hv).symm
theorem revT : s.rev.T = reflect (s.d+s.e) s.T := by
  rw [T, T, reflect_mul _ _ h.hu (reflect_le h.hv)]
  simp only [rev,reflect_reflect]

theorem reversed : s.rev.Fits w g t := by
  refine ⟨h.width,reflect_le h.hu,reflect_le h.hv,reflect_le h.hx,reflect_le h.hy,
    ?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [rev, coeff_reflect, revAt_zero, revAt_le (le_refl _), Nat.sub_self] using h.endpoints.symm
  · have hf := congrArg (reflect (s.d+s.e)) h.full
    rwa [bar_reflect h.width, reflect_add, reflect_mul _ _ h.hx h.hv,
      reflect_mul _ _ h.hu h.hy] at hf
  · rw [h.revP, weight_reflect, h.oddP]
  · rw [h.revT, weight_reflect, h.oddT]
  · rw [h.revA, h.revC, h.revB, h.revE, weight_reflect, weight_reflect,
      weight_reflect, weight_reflect]
    exact h.product
  · rw [h.revB, h.revE, weight_reflect, weight_reflect]
    exact h.outer
  · rw [h.revM, h.revA, h.revC, weight_reflect, weight_reflect, weight_reflect]
    exact h.mid
  · rw [h.revA, h.revC, weight_reflect, weight_reflect]
    exact h.profile

theorem degA : s.A.natDegree ≤ s.d+s.e := natDegree_mul_le.trans (Nat.add_le_add h.hx h.hy)
theorem degC : s.C.natDegree ≤ s.d+s.e := natDegree_mul_le.trans (Nat.add_le_add h.hx' h.hy')
theorem degB : s.B.natDegree ≤ s.d+s.e :=
  natDegree_mul_le.trans (Nat.add_le_add h.hx (reflect_le h.hy'))
theorem degE : s.E.natDegree ≤ s.d+s.e :=
  natDegree_mul_le.trans (Nat.add_le_add h.hx' (reflect_le h.hy))
theorem degM : s.M.natDegree ≤ s.d+s.e :=
  (natDegree_add_le _ _).trans (max_le
    (natDegree_mul_le.trans (Nat.add_le_add h.hx (reflect_le h.hy)))
    (natDegree_mul_le.trans (Nat.add_le_add h.hx' (reflect_le h.hy'))))

theorem revRows : s.rev.rows = s.rows.rev w := by
  rw [rows, h.revA, h.revC, h.revB, h.revM, h.revE, code_reflect h.degA,
    code_reflect h.degC, code_reflect h.degB, code_reflect h.degM, code_reflect h.degE,
    ← h.width]
  rfl

theorem fromRev (hr : matchRows w g s.rev.rows) : matchRows w g s.rows := by
  have hrr := h.reversed.revRows.symm
  have e : s.rev.rev = s := by simp [rev]
  rw [e] at hrr
  simp only [matchRows, h.revRows, Bool.or_eq_true, Bool.and_eq_true] at hr ⊢
  rw [h.revRows] at hrr
  simp only [hrr] at hr
  tauto

theorem end_bits : code s.v % 2 = (code s.v >>> (8*s.e)) % 2 := by
  have eq : (code s.v).testBit 0 = (code s.v >>> (8*s.e)).testBit 0 := by
    rw [Nat.testBit_shiftRight, Nat.add_zero, code_bit', code_bit]
    simp [h.endpoints]
  simp only [Nat.testBit_zero, decide_eq_decide] at eq
  omega

theorem checkedRows (ht : rowsTest t w g s.d s.e (code s.u) (code s.v) (code s.x) (code s.y)) :
    matchRows w g s.rows := by
  have hd := h.bound
  have hA := code_wt s.A (h.degA.trans_lt (by omega))
  have hC := code_wt s.C (h.degC.trans_lt (by omega))
  have hB := code_wt s.B (h.degB.trans_lt (by omega))
  have hE := code_wt s.E (h.degE.trans_lt (by omega))
  have hM := code_wt s.M (h.degM.trans_lt (by omega))
  have small {p q : F} (hp : p.natDegree ≤ s.d) (hq : q.natDegree ≤ s.e) :
      p.natDegree+q.natDegree < 255 := by omega
  have hchecks : (code s.v % 2 == (code s.v >>> (8*s.e)) % 2) &&
        (wt (code s.A)*wt (code s.C) == wt (code s.B)*wt (code s.E)) &&
        (wt (code s.B)+wt (code s.E) == w) &&
        (wt (code s.M) == wt (code s.A)+wt (code s.C)) := by
    rw [hA, hB, hC, hE, hM]
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨⟨h.end_bits,h.product⟩,h.outer⟩,h.mid⟩
  have hsize : sizes t w g (wt (code s.A)) (wt (code s.C)) := by
    rw [hA,hC]
    exact h.profile.pair
  simp only [rowsTest, ← code_add s.x s.u, ← code_add s.y s.v, ← code_reflect h.hy,
    ← code_reflect h.hy', ← code_mul _ _ (small h.hx h.hy),
    ← code_mul _ _ (small h.hx' h.hy'), ← code_mul _ _ (small h.hx (reflect_le h.hy')),
    ← code_mul _ _ (small h.hx' (reflect_le h.hy)), ← code_mul _ _ (small h.hx (reflect_le h.hy)),
    ← code_mul _ _ (small h.hx' (reflect_le h.hy')), ← code_add] at ht
  unfold A B C E M at hchecks
  unfold A C at hsize
  rw [if_pos hsize, if_pos hchecks] at ht
  exact ht

end Fits
end State

