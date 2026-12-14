import Diffraction.Enumeration.Slices
import Mathlib.Algebra.Field.ZMod

/-! Necessary factor constraints of the finite search. They hold both for
the original factors over ℤ and for their reductions over the field of two
elements. No parity test is used to infer integer homometry. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Enumeration
open MvPolynomial Finset Routing
variable {ι R S : Type*} [CommSemiring R] [CommSemiring S] {x : ι}
  {d u v : Index ι} {P Q U V : Poly ι R}

abbrev Bit := ZMod 2
def parity : Poly ι ℤ →+* Poly ι Bit := MvPolynomial.map (Int.castRingHom Bit)

theorem bit_one {r : Bit} (h : r ≠ 0) : r = 1 := by
  have := r.val_lt
  have := mt r.val_eq_zero.mp h
  exact (ZMod.natCast_zmod_val r).symm.trans (by rw [show r.val = 1 by omega,Nat.cast_one])

theorem Factors.change_ring (h : Factors d P Q u v U V) (φ : R →+* S) :
    Factors d (MvPolynomial.map φ P) (MvPolynomial.map φ Q) u v
      (MvPolynomial.map φ U) (MvPolynomial.map φ V) := by
  refine ⟨h.split,h.fitU.map φ,h.fitV.map φ,?_,?_⟩
  · rw [h.first,map_mul]
  · rw [h.second,map_mul,map_rev]

/-- Algebraic tests applied to each ordered pair of candidate factors.
The second factor may have padding at either end of a transverse axis. -/
structure Restrictions (x : ι) (u v : Index ι) (U V : Poly ι R) : Prop where
  fitU : Fits u U
  fitV : Fits v V
  tightU : Tight u U
  edgesV : ∀ i, Touch V i 0 ∨ Touch V i (v i)
  endsV : Touch V x 0 ∧ Touch V x (v x)
  face : front x V = front x (rev v V)
  width : 2 ≤ v x
  differentU : U ≠ rev u U
  differentV : V ≠ rev v V

theorem Restrictions.last (r : Restrictions x u v U V) (a : Index ι)
    (ha : a ≤ v) (last : a x = v x) : coeff a V = coeff (v-a) V := by
  have zero : (v-a) x = 0 := by rw [Finsupp.tsub_apply,last,Nat.sub_self]
  have he := first_reverse r.fitV r.face (v-a) (sub_bound v a) zero
  rw [twice_sub ha] at he
  exact he.symm

variable [Fintype ι] [DecidableEq ι] {w : Point ι} {A B : Routing.Mask ι}

/-- Inputs to the reduction, after trimming layers empty in both masks. -/
structure Problem (x : ι) (w : Point ι) (A B : Routing.Mask ι) : Prop where
  insideA : A ⊆ box w
  insideB : B ⊆ box w
  joint : Joint w A B
  same : Homometric A B
  contacts : Match x w A B
  live : Cross x Face w A
  dead : ¬ Cross x Face w B

theorem Problem.left (h : Problem x w A B) : ∃ p ∈ A, p x = 0 := by
  obtain ⟨p,path,exit⟩ := h.live
  clear exit
  induction path with
  | start hp left => exact ⟨_,hp,left⟩
  | next _ _ _ ih => exact ih

theorem Problem.different (h : Problem x w A B) (R : Type*) [CommSemiring R] [Nontrivial R] :
    code R A ≠ code R B := by
  intro e
  exact h.dead (code_eq h.insideA h.insideB e ▸ h.live)

theorem Problem.not_inverted (h : Problem x w A B) (R : Type*) [CommSemiring R] [Nontrivial R] :
    rev (cap w) (code R A) ≠ code R B := by
  intro e
  rw [← code_inverted R h.insideA] at e
  have eq := code_eq (inverted_inside h.insideA) h.insideB e
  exact h.dead (eq ▸ inverted_cross h.live)

/-- Extreme-layer survival follows from the *binary output* and the
product identities in the target ring. -/
theorem Problem.restrict {R : Type*} [CommRing R] [IsDomain R] {U V : Poly ι R}
    (h : Problem x w A B) (f : Factors (cap w) (code R A) (code R B) u v U V) :
    Restrictions x u v U V := by
  obtain ⟨p,hp,e⟩ := h.left
  have hq := (h.contacts p (.inl e)).mp hp
  have left : Touch (code R A) x 0 := by simpa [e] using touch_code (R:=R) h.insideA hp x
  have other : Touch (code R B) x 0 := by simpa [e] using touch_code (R:=R) h.insideB hq x
  have face := first_code R h.insideA h.insideB h.contacts
  obtain ⟨tight,edges⟩ := f.extremes (tight_codes R h.insideA h.insideB h.joint)
  refine ⟨f.fitU,f.fitV,tight,edges,f.left_face left other,
    f.contacts left face,f.wide left face (h.different R),?_,?_⟩
  · intro pal
    apply h.not_inverted R
    rw [f.flipped.2,← pal,f.second]
  · intro pal
    exact h.different R (f.first.trans ((congrArg (U * ·) pal).trans f.second.symm))

/-- Every admissible pair occurs in both the signed-factor and parity
searches, with common factor lengths on every axis. -/
theorem signed_and_parity (h : Problem x w A B) :
    ∃ u v U V, Factors (cap w) (code ℤ A) (code ℤ B) u v U V ∧
      Primitive U ∧ Primitive V ∧ IsRelPrime V (rev v V) ∧
      Restrictions x u v U V ∧
      Factors (cap w) (code Bit A) (code Bit B) u v (parity U) (parity V) ∧
      Restrictions x u v (parity U) (parity V) := by
  obtain ⟨p,hp,_⟩ := h.left
  obtain ⟨u,v,U,V,f,cp,pu,pv⟩ :=
    mask_factorization h.insideA h.insideB h.joint h.same ⟨p,hp⟩
  have fp := f.change_ring (Int.castRingHom Bit)
  rw [map_code,map_code] at fp
  exact ⟨u,v,U,V,f,pu,pv,cp,h.restrict f,fp,h.restrict fp⟩

omit [DecidableEq ι] in
theorem factor_lengths (f : Factors (cap w) P Q u v U V) (pos : ∀ i, 0 < w i) (i : ι) :
    (u i + 1) + (v i + 1) = (w i).toNat + 1 := by
  have h := DFunLike.congr_fun f.split i
  rw [Finsupp.add_apply,cap_apply] at h
  have := pos i
  omega

end Diffraction.Enumeration
