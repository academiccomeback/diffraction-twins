import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Data.Finsupp.Fintype
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
import Mathlib.RingTheory.Int.Basic

/-! Coordinatewise reversal inside a prescribed box of exponents. A factor
may leave empty layers on either end. All products below retain these
possibly padded dimensions. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Enumeration
open Finset MvPolynomial

abbrev Index (ι : Type*) := ι →₀ ℕ
abbrev Poly (ι R : Type*) [CommSemiring R] := MvPolynomial ι R

variable {ι R S : Type*} [CommSemiring R] [CommSemiring S]
  {d e a : Index ι} {P Q : Poly ι R}

def Fits (d : Index ι) (P : Poly ι R) : Prop := ∀ i, degreeOf i P ≤ d i
def Touch (P : Poly ι R) (i : ι) (k : ℕ) : Prop := ∃ z ∈ P.support, z i = k

theorem Fits.bound (h : Fits d P) (ha : a ∈ P.support) : a ≤ d :=
  Finsupp.le_def.mpr fun i => (le_degreeOf_of_mem_support i ha).trans (h i)

theorem fits_iff : Fits d P ↔ ∀ a ∈ P.support, a ≤ d :=
  ⟨fun h _ ha => h.bound ha,fun h i => degreeOf_le_iff.mpr fun z hz => h z hz i⟩

theorem Fits.zero (h : Fits d P) (ne : ¬ a ≤ d) : coeff a P = 0 :=
  notMem_support_iff.mp (fun ha => ne (h.bound ha))

theorem Fits.mul (hp : Fits d P) (hq : Fits e Q) : Fits (d+e) (P*Q) := by
  intro i
  rw [Finsupp.add_apply]
  exact (degreeOf_mul_le i P Q).trans (Nat.add_le_add (hp i) (hq i))

theorem Fits.map (hp : Fits d P) (φ : R →+* S) : Fits d (MvPolynomial.map φ P) := by
  apply fits_iff.mpr
  intro a ha
  apply hp.bound
  rw [MvPolynomial.mem_support_iff, coeff_map] at ha
  exact MvPolynomial.mem_support_iff.mpr (ne_zero_of_map ha)

theorem degree_product [NoZeroDivisors R] (i : ι) (hp : P ≠ 0) (hq : Q ≠ 0) :
    degreeOf i (P*Q) = degreeOf i P + degreeOf i Q := by
  classical
  let E := (renameEquiv R (Equiv.optionSubtypeNe i).symm).trans
    (optionEquivLeft R { j // j ≠ i })
  simp only [degreeOf_eq_natDegree]
  change (E (P*Q)).natDegree = (E P).natDegree + (E Q).natDegree
  rw [map_mul]
  apply Polynomial.natDegree_mul
  · exact fun h => hp (E.injective (h.trans (map_zero E).symm))
  · exact fun h => hq (E.injective (h.trans (map_zero E).symm))

/-- Reflect exponent vectors coordinate by coordinate. The support condition
is needed for involutivity since subtraction in ℕ is truncated. -/
def rev (d : Index ι) : Poly ι R →+ Poly ι R where
  toFun := AddMonoidAlgebra.mapDomain (d - ·)
  map_zero' := AddMonoidAlgebra.mapDomain_zero _
  map_add' := AddMonoidAlgebra.mapDomain_add _

@[simp] theorem rev_term (d a : Index ι) (r : R) :
    rev d (monomial a r) = monomial (d-a) r := by
  change AddMonoidAlgebra.mapDomain (d - ·) (AddMonoidAlgebra.single a r) = _
  rw [AddMonoidAlgebra.mapDomain_single,single_eq_monomial]

theorem twice_sub (h : a ≤ d) : d - (d-a) = a := by
  ext i
  simp only [Finsupp.tsub_apply]
  have := h i
  omega

theorem sub_bound (d a : Index ι) : d-a ≤ d := by
  apply Finsupp.le_def.mpr
  intro i
  rw [Finsupp.tsub_apply]
  omega

theorem rev_rev (hp : Fits d P) : rev d (rev d P) = P := by
  rw [← support_sum_monomial_coeff P, map_sum, map_sum]
  apply sum_congr rfl
  intro z hz
  rw [rev_term,rev_term,twice_sub (hp.bound hz)]

theorem rev_ne_zero (hp : Fits d P) (hn : P ≠ 0) : rev d P ≠ 0 := by
  intro h
  exact hn (by rw [← rev_rev hp, h,map_zero])

theorem rev_mul (hp : Fits d P) (hq : Fits e Q) :
    rev (d+e) (P*Q) = rev d P * rev e Q := by
  rw [← support_sum_monomial_coeff P, ← support_sum_monomial_coeff Q]
  simp_rw [map_sum, sum_mul, mul_sum, map_sum]
  apply sum_congr rfl
  intro y hy
  apply sum_congr rfl
  intro z hz
  have h : d + e - (y+z) = (d-y) + (e-z) := by
    ext i
    have := hp.bound hy i
    have := hq.bound hz i
    simp only [Finsupp.add_apply,Finsupp.tsub_apply]
    omega
  rw [monomial_mul,rev_term,rev_term,rev_term,monomial_mul,h]

theorem coeff_rev (hp : Fits d P) (ha : a ≤ d) :
    coeff a (rev d P) = coeff (d-a) P := by
  classical
  conv_lhs => rw [← support_sum_monomial_coeff P, map_sum, coeff_sum]
  rw [sum_eq_single (d-a)]
  · rw [rev_term,coeff_monomial,twice_sub ha,if_pos rfl]
  · intro z hz ne
    have no : d-z ≠ a := by
      intro he
      exact ne (by rw [← he,twice_sub (hp.bound hz)])
    rw [rev_term,coeff_monomial,if_neg no]
  · intro h
    rw [notMem_support_iff.mp h]
    simp

theorem fits_rev (d : Index ι) (P : Poly ι R) : Fits d (rev d P) := by
  classical
  apply fits_iff.mpr
  intro a ha
  by_contra ne
  apply MvPolynomial.mem_support_iff.mp ha
  rw [← support_sum_monomial_coeff P, map_sum, coeff_sum]
  apply sum_eq_zero
  intro z _
  have h : d-z ≠ a := by rintro rfl; exact ne (sub_bound _ _)
  rw [rev_term,coeff_monomial,if_neg h]

theorem map_rev (φ : R →+* S) (d : Index ι) (P : Poly ι R) :
    MvPolynomial.map φ (rev d P) = rev d (MvPolynomial.map φ P) := by
  rw [← support_sum_monomial_coeff P]
  simp only [map_sum,rev_term,map_monomial]

def ones : Poly ι R →+* R := MvPolynomial.eval (fun _ => 1)

@[simp] theorem ones_term (a : Index ι) (r : R) : ones (monomial a r) = r := by
  simp [ones, eval_monomial,Finsupp.prod]

@[simp] theorem ones_rev (d : Index ι) (P : Poly ι R) : ones (rev d P) = ones P := by
  rw [← support_sum_monomial_coeff P]
  simp only [map_sum,rev_term,ones_term]

theorem constant_of_degree (h : ∀ i, degreeOf i P = 0) : P = C (coeff 0 P) := by
  rw [C_apply]
  apply eq_monomial_of_support_subset_singleton
  intro a ha
  ext i
  have := le_degreeOf_of_mem_support i ha
  rw [h i] at this
  exact Nat.eq_zero_of_le_zero this

end Diffraction.Enumeration
