import Diffraction.Family.Width
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! Ordinary bivariate polynomials for three-row masks. The outer variable
records the row. Embedding into the Laurent ring transports the given
autocorrelation identity to the ordinary polynomial ring. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Family.Three
open General Finset Polynomial
variable {w g : ℕ} {p q : XY}

abbrev R := Polynomial ℤ
abbrev S := Polynomial R

def rowPoly (w : ℕ) (p : XY) (y : ℕ) : R :=
  ∑ i ∈ range w, monomial i (atXY p i y)

def tri (a b c : R) : S := C a + C b * X + C c * X^2
def raw (w : ℕ) (p : XY) := tri (rowPoly w p 0) (rowPoly w p 1) (rowPoly w p 2)
def flipped (w : ℕ) (p : XY) :=
  tri (reflect (w-1) (rowPoly w p 2)) (reflect (w-1) (rowPoly w p 1))
    (reflect (w-1) (rowPoly w p 0))

theorem rowPoly_coeff (hp : InBox w 3 p) (y i : ℕ) :
    (rowPoly w p y).coeff i = atXY p i y := by
  simp only [rowPoly,finsetSum_coeff,coeff_monomial,sum_ite_eq',mem_range]
  split
  · rfl
  · symm
    by_contra h
    have := hp i y h
    omega

theorem rowPoly_degree (hp : InBox w 3 p) (y : ℕ) : (rowPoly w p y).natDegree ≤ w-1 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [rowPoly_coeff hp]
  by_contra h
  have := hp i y h
  omega

theorem rowPoly_pop (w : ℕ) (p : XY) (y : ℕ) : eval 1 (rowPoly w p y) = pop w p y := by
  simp [rowPoly,pop,eval_finsetSum]

theorem tri_coeff (a b c : R) (j : ℕ) :
    (tri a b c).coeff j = if j = 0 then a else if j = 1 then b else if j = 2 then c else 0 := by
  simp only [tri,coeff_add,coeff_C,coeff_C_mul_X,coeff_C_mul_X_pow]
  split_ifs <;> simp_all

@[simp] theorem tri_zero (a b c : R) : (tri a b c).coeff 0 = a := by simp [tri_coeff]
@[simp] theorem tri_one (a b c : R) : (tri a b c).coeff 1 = b := by simp [tri_coeff]
@[simp] theorem tri_two (a b c : R) : (tri a b c).coeff 2 = c := by simp [tri_coeff]

private def embedX : R →+* XY := eval₂RingHom (Int.castRingHom XY) Xcell
private def embed : S →+* XY := eval₂RingHom embedX Ycell

private theorem embedX_at (f : R) (i j : ℤ) :
    atXY (embedX f) i j = if 0 ≤ i ∧ j = 0 then f.coeff i.toNat else 0 := by
  induction f using Polynomial.induction_on' with
  | add a b ha hb =>
    rw [map_add,atXY_add,ha,hb,coeff_add]
    split <;> simp
  | monomial n z =>
    change atXY (eval₂ (Int.castRingHom XY) Xcell (monomial n z)) i j = _
    rw [eval₂_monomial,Xcell_pow,show (Int.castRingHom XY) z = dot 0 0 z by
      change (z : XY) = _
      simp only [dot,AddMonoidAlgebra.intCast_def,Int.cast_id]]
    rw [dot_mul,dot_at,coeff_monomial,mul_one,zero_add,zero_add]
    split_ifs <;> first | rfl | omega

private theorem embed_at (f : S) (i j : ℤ) :
    atXY (embed f) i j =
      if 0 ≤ i ∧ 0 ≤ j then (f.coeff j.toNat).coeff i.toNat else 0 := by
  induction f using Polynomial.induction_on' with
  | add a b ha hb =>
    rw [map_add,atXY_add,ha,hb,coeff_add,coeff_add]
    split <;> simp
  | monomial n a =>
    change atXY (eval₂ embedX Ycell (monomial n a)) i j = _
    rw [eval₂_monomial,Ycell_pow,mul_comm,shift,sub_zero,embedX_at,coeff_monomial]
    split_ifs <;> try simp only [coeff_zero]
    all_goals first | rfl | omega

private theorem embed_injective : Function.Injective embed := by
  intro f g e
  apply Polynomial.ext
  intro j
  apply Polynomial.ext
  intro i
  have h := congrArg (fun m => atXY m i j) e
  simpa [embed_at] using h

private theorem raw_coeff (hp : InBox w 3 p) (i j : ℕ) :
    ((raw w p).coeff j).coeff i = atXY p i j := by
  rw [raw,tri_coeff]
  split_ifs with h₀ h₁ h₂
  · rw [h₀,rowPoly_coeff hp]
  · rw [h₁,rowPoly_coeff hp]
  · rw [h₂,rowPoly_coeff hp]
  · rw [coeff_zero]
    by_contra! h
    have := hp i j (Ne.symm h)
    omega

private theorem embed_raw (hp : InBox w 3 p) : embed (raw w p) = p := by
  apply plane_ext
  intro i j
  rw [embed_at,raw_coeff hp]
  split
  · rw [Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega)]
  · symm
    by_contra h
    have := hp i j h
    omega

private theorem flip_row (hw : 0 < w) (hp : InBox w 3 p) (i j : ℕ) :
    (reflect (w-1) (rowPoly w p j)).coeff i = atXY p ((w:ℤ)-1-i) j := by
  rw [coeff_reflect,rowPoly_coeff hp]
  by_cases h : i ≤ w-1
  · rw [revAt_le h,show ((w-1-i:ℕ):ℤ) = (w:ℤ)-1-i by omega]
  · rw [revAt_eq_self_of_lt (by omega)]
    have a : atXY p i j = 0 := by by_contra he; have := hp i j he; omega
    rw [a]
    symm
    by_contra he
    have := hp _ _ he
    omega

private theorem embed_flipped (hw : 0 < w) (hp : InBox w 3 p) :
    embed (flipped w p) = dot ((w:ℤ)-1) 2 1 * turn p := by
  apply plane_ext
  intro i j
  rw [embed_at,shift,atXY_turn,neg_sub,neg_sub]
  split
  · rw [flipped,tri_coeff]
    split_ifs with h₀ h₁ h₂
    · rw [flip_row hw hp,Int.toNat_of_nonneg (by omega),show 2-j = ((2:ℕ):ℤ) by omega]
    · rw [flip_row hw hp,Int.toNat_of_nonneg (by omega),show 2-j = ((1:ℕ):ℤ) by omega]
    · rw [flip_row hw hp,Int.toNat_of_nonneg (by omega),show 2-j = ((0:ℕ):ℤ) by omega]
    · rw [coeff_zero]
      symm
      by_contra he
      have := hp _ _ he
      omega
  · symm
    by_contra he
    have := hp _ _ he
    omega

theorem ordinary_corr (a : Admissible w g p q) :
    raw w p * flipped w p = raw w q * flipped w q := by
  apply embed_injective
  rw [map_mul,map_mul,embed_raw a.boxA,embed_raw a.boxB,
    embed_flipped a.positive a.boxA,embed_flipped a.positive a.boxB,
    mul_left_comm p,mul_left_comm q]
  exact congrArg (_ * ·) a.homometric

end Diffraction.Family.Three
