import Diffraction.Family.Reciprocal
import Diffraction.Family.State

/-! Row reduction from integral mask polynomials to the binary test. Binary
entries ensure that the integer populations and the full row are recovered
exactly after reduction. -/

set_option autoImplicit false
noncomputable section
namespace Diffraction.Family.Three
open General General.Horizontal Packed Polynomial Finset
variable {w g : ℕ} {p q : XY}

def binaryPoly : R →+* F := Polynomial.mapRingHom (Int.castRingHom (ZMod 2))
def row (w : ℕ) (p : XY) (j : ℕ) := binaryPoly (rowPoly w p j)
def columns (w : ℕ) (p : XY) := row w p 0 + row w p 1 + row w p 2

def codes (w : ℕ) (p q : XY) : Rows :=
  ⟨code (row w p 0),code (row w p 2),code (row w q 0),code (row w q 1),code (row w q 2)⟩

theorem binaryReflect (d : ℕ) (f : R) :
    binaryPoly (reflect d f) = reflect d (binaryPoly f) :=
  (reflect_map (Int.castRingHom (ZMod 2)) f d).symm

theorem binaryDegree (f : R) : (binaryPoly f).natDegree ≤ f.natDegree :=
  natDegree_map_le

theorem rowDegree (hp : InBox w 3 p) (j : ℕ) : (row w p j).natDegree ≤ w-1 :=
  (binaryDegree _).trans (rowPoly_degree hp j)

theorem rowCoeff (hp : InBox w 3 p) (i j : ℕ) :
    (row w p j).coeff i = ((atXY p i j : ℤ) : ZMod 2) := by
  change ((rowPoly w p j).map (Int.castRingHom (ZMod 2))).coeff i = _
  rw [coeff_map,rowPoly_coeff hp]
  rfl

private theorem wtSum {f : F} (hw : 0 < w) (hf : f.natDegree ≤ w-1) :
    (weight f : ℤ) = ∑ i ∈ range w, flag (f.coeff i ≠ 0) := by
  rw [Packed.weight, show f.support = (range w).filter (fun i => f.coeff i ≠ 0) by
    ext i
    rw [mem_support_iff, mem_filter, mem_range, and_iff_right_of_imp]
    intro hi
    have := le_natDegree_of_ne_zero hi
    omega]
  simp only [← sum_boole, flag]
  refine sum_congr rfl (fun i _ => ?_)
  split_ifs <;> rfl

theorem rowPop (hw : 0 < w) (hp : InBox w 3 p) (hb : Binary p) (j : ℕ) :
    (weight (row w p j) : ℤ) = pop w p j := by
  rw [wtSum hw (rowDegree hp _), pop]
  refine sum_congr rfl fun i _ => ?_
  rw [rowCoeff hp]
  rcases hb i j with h|h <;> simp [h,flag]

theorem columnWt (hw : 0 < w) (hp : InBox w 3 p) :
    (weight (columns w p) : ℤ) = oddCount p := by
  have bound : (columns w p).natDegree ≤ w-1 :=
    (natDegree_add_le _ _).trans (max_le
      ((natDegree_add_le _ _).trans (max_le (rowDegree hp _) (rowDegree hp _))) (rowDegree hp _))
  rw [wtSum hw bound, odd_sum hp]
  refine sum_congr rfl fun i _ => ?_
  simp only [columns,coeff_add,rowCoeff hp,column_eq hp,triple,map_add,
    Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  simp only [residue,AddMonoidAlgebra.liftNCRingHom_single,MonoidHom.one_apply,mul_one]
  rfl

theorem rowFull (hp : InBox w 3 p) (hb : Binary p) (h : pop w p 1 = w) :
    row w p 1 = bar w := by
  ext i
  rw [rowCoeff hp,bar_coeff]
  by_cases hi : i < w
  · rw [(pop_full hb w 1).mp h i hi,Int.cast_one,if_pos hi]
  · have e : atXY p i (1:ℕ) = 0 := by
      by_contra hh
      have := hp i (1:ℕ) hh
      omega
    rw [e,Int.cast_zero,if_neg hi]

private theorem endpointBit :
    ∀ x y u v b c : ZMod 2, x*y=x*(b+c) → (x+u)*(y+v)=(x+u)*b →
      x*v+u*y=1 → x*b+(x+u)*(b+c)=1 → v=c := by decide +kernel

structure Reduced (w : ℕ) (p q : XY) (s : Packed.State) : Prop where
  hw : w = s.d+s.e+1
  hu : s.u.natDegree ≤ s.d
  hv : s.v.natDegree ≤ s.e
  hx : s.x.natDegree ≤ s.d
  hy : s.y.natDegree ≤ s.e
  A : row w p 0 = s.A
  C : row w p 2 = s.C
  B : row w q 0 = s.B
  M : row w q 1 = s.M
  E : row w q 2 = s.E
  J : row w p 1 = s.x*s.v+s.u*s.y

private theorem plus_twice (x y : F) : x+(x+y)=y := by
  rw [← add_assoc,CharTwo.add_self_eq_zero,zero_add]

theorem reduceRows (a : Admissible w g p q) (hg : 0 < g) :
    ∃ s, Reduced w p q s := by
  obtain ⟨x,y,b,c,hw,hp,hq⟩ := factored a hg
  unfold reverseLin at hq
  obtain ⟨hA,hJ,hC⟩ := row_factors hp
  obtain ⟨hB,hM,hE⟩ := row_factors hq
  have hx : (binaryPoly x).natDegree ≤ span x y := (binaryDegree _).trans (le_max_left _ _)
  have hy : (binaryPoly y).natDegree ≤ span x y := (binaryDegree _).trans (le_max_right _ _)
  have hb : (binaryPoly b).natDegree ≤ span b c := (binaryDegree _).trans (le_max_left _ _)
  have hc : (binaryPoly c).natDegree ≤ span b c := (binaryDegree _).trans (le_max_right _ _)
  let s : Packed.State := ⟨span x y,span b c,binaryPoly x + binaryPoly y,
    binaryPoly b + binaryPoly c,binaryPoly x,binaryPoly b⟩
  refine ⟨s,show w=span x y+span b c+1 by have := a.positive; omega,
    (natDegree_add_le _ _).trans (max_le hx hy), (natDegree_add_le _ _).trans (max_le hb hc),
    hx,hb,?_,?_,?_,?_,?_,?_⟩
  · simp only [row,hA,map_mul,s,Packed.State.A]
  · simp only [row,hC,map_mul,s,Packed.State.C,plus_twice]
  · simp only [row,hB,map_mul,binaryReflect,s,Packed.State.B,plus_twice]
  · simp only [row,hM,map_add,map_mul,binaryReflect,s,Packed.State.M,plus_twice]
  · simp only [row,hE,map_mul,binaryReflect,s,Packed.State.E,plus_twice]
  · simp only [row,hJ,map_add,map_mul,s,mul_add,add_mul]
    rw [add_add_add_comm,CharTwo.add_self_eq_zero,zero_add]

namespace Reduced
variable {s : Packed.State} (r : Reduced w p q s)
include r

theorem contact (a : Admissible w g p q) (hg : 0 < g) :
    s.v.coeff 0 = s.v.coeff s.e := by
  have e (j : ℕ) : (row w p j).coeff 0 = (row w q j).coeff 0 := by
    rw [rowCoeff a.boxA,rowCoeff a.boxB,a.ends _ _ (by simp)]
  have u := e 0
  have v := e 2
  have z := e 1
  have j := rowFull a.boxA a.binaryA (projected a hg).1
  have x' : (row w p 1).coeff 0 = 1 := by rw [j,bar_coeff,if_pos a.positive]
  have y' := z.symm.trans x'
  rw [r.A,r.B] at u
  rw [r.C,r.E] at v
  rw [r.J] at x'
  rw [r.M] at y'
  have at_zero (f g : F) : (f*g).coeff 0=f.coeff 0*g.coeff 0 := by simp [coeff_mul]
  simp only [Packed.State.A,Packed.State.B,Packed.State.C,Packed.State.E,Packed.State.M,
    at_zero,coeff_add,coeff_reflect,revAt_zero]
    at u v x' y'
  exact endpointBit _ _ _ _ _ _ u v x' y'

theorem polyP : columns w p = s.P := by
  rw [columns,r.A,r.J,r.C,Packed.State.A,Packed.State.C,Packed.State.P]
  rw [mul_add (s.x+s.u), add_mul, add_mul]
  have h : ∀ a b c d : F, a+(b+c)+(a+c+(b+d)) = d := by
    intro a b c d
    calc
      _ = (a+a)+(b+b)+(c+c)+d := by ring
      _ = _ := by simp [CharTwo.add_self_eq_zero]
  exact h _ _ _ _

theorem polyT : columns w q = s.T := by
  rw [columns,r.B,r.M,r.E,Packed.State.B,Packed.State.M,Packed.State.E,Packed.State.T,
    reflect_add]
  have h : ∀ a b c d : F,
      a*(b+d)+(a*b+(a+c)*(b+d))+(a+c)*b = c*d := by
    intro a b c d
    calc
      _ = ((a*b+a*b)+(a*b+a*b))+(a*d+a*d)+(c*b+c*b)+c*d := by ring
      _ = _ := by simp [CharTwo.add_self_eq_zero]
  exact h _ _ _ _

theorem as_codes : codes w p q = s.rows := by
  rw [codes,r.A,r.C,r.B,r.M,r.E]
  rfl

theorem fits (a : Admissible w g p q) (hg : 0 < g) (hg' : g ≤ 11) (hw : w ≤ 7*g+5) :
    ∃ t, s.Fits w g t := by
  obtain ⟨mid,mm,other,prod⟩ := projected a hg
  have pf := rowFull a.boxA a.binaryA mid
  rw [r.J] at pf
  have wa := rowPop a.positive a.boxA a.binaryA 0
  have wc := rowPop a.positive a.boxA a.binaryA 2
  have wb := rowPop a.positive a.boxB a.binaryB 0
  have wm := rowPop a.positive a.boxB a.binaryB 1
  have we := rowPop a.positive a.boxB a.binaryB 2
  rw [r.A] at wa
  rw [r.C] at wc
  rw [r.B] at wb
  rw [r.M] at wm
  rw [r.E] at we
  have wp := columnWt a.positive a.boxA
  have wq := columnWt a.positive a.boxB
  rw [r.polyP] at wp
  rw [r.polyT] at wq
  obtain ⟨l,k,hl,hk,row,top,bt,hp,hq,ht⟩ := column_counts a hg
  have eqprod : Packed.weight s.A * Packed.weight s.C = Packed.weight s.B * Packed.weight s.E := by
    rw [← wa,← wc,← wb,← we] at prod
    exact_mod_cast prod
  refine ⟨Packed.weight s.T,r.hw,r.hu,r.hv,r.hx,r.hy,r.contact a hg,pf,
    by omega,rfl,eqprod,by omega,by omega,?_⟩
  let e := min (Packed.weight s.B) (Packed.weight s.E)
  have he : 2*e ≤ w := by unfold e; omega
  have hprod : Packed.weight s.A * Packed.weight s.C = e*(w-e) := by
    unfold e
    rcases le_total (Packed.weight s.B) (Packed.weight s.E) with h | h
    · rw [min_eq_left h,eqprod,show w-Packed.weight s.B=Packed.weight s.E by omega]
    · rw [min_eq_right h,eqprod,show w-Packed.weight s.E=Packed.weight s.B by omega,mul_comm]
  have hprod' : (Packed.weight s.A:ℤ) * Packed.weight s.C = e*((w:ℤ)-e) := by
    rw [← Nat.cast_sub (by omega : e ≤ w)]
    exact_mod_cast hprod
  obtain ⟨hpos,hwidth⟩ := width_squared a hg
  obtain ⟨h₁,h₂⟩ := narrow (by omega : (0:ℤ)<g) (by omega) (by omega) hpos hwidth
    (by omega) hprod' (by omega) (by omega)
  exact profileN hg hg' (by omega) hw he (by omega) (k := k.toNat)
    (by unfold e; omega) hprod (by omega) (by omega) (by omega)

end Reduced

