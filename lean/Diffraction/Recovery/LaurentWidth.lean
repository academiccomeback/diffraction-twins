import Diffraction.General.Seed

/-!
# Narrow products of Laurent polynomials

The extreme exponents in a product come from a unique pair of terms,
so their coefficients cannot cancel. In particular a product confined
to two consecutive exponents has a one-term factor. This argument
requires only a domain, with no assumption about unique factorization.
-/

set_option autoImplicit false
noncomputable section
namespace Diffraction.Direct
open AddMonoidAlgebra Finset General

variable {R : Type*} [CommRing R] [IsDomain R] {p q : AddMonoidAlgebra R ℤ}

def MonoTerm (p : AddMonoidAlgebra R ℤ) : Prop :=
  ∃ (k : ℤ) (a : R), p = single k a

omit [IsDomain R] in
theorem extremes (hp : p ≠ 0) :
    ∃ l r : ℤ, l ∈ p.coeff.support ∧ r ∈ p.coeff.support ∧
      ∀ i ∈ p.coeff.support, l ≤ i ∧ i ≤ r := by
  have h : p.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (mt coeff_eq_zero.mp hp)
  exact ⟨_,_,min'_mem _ h,max'_mem _ h,
    fun i hi => ⟨min'_le _ _ hi,le_max' _ _ hi⟩⟩

omit [IsDomain R] in
theorem one_term {k : ℤ} (h : ∀ i ∈ p.coeff.support, k ≤ i ∧ i ≤ k) :
    MonoTerm p := by
  refine ⟨k,p.coeff k,?_⟩
  apply AddMonoidAlgebra.ext
  ext i
  by_cases hi : k = i
  · simp [hi]
  have hnot : i ∉ p.coeff.support := fun hmem => hi (le_antisymm (h _ hmem).1 (h _ hmem).2)
  simp [Finsupp.notMem_support_iff.mp hnot,hi]

theorem product_range (hpq : p*q ≠ 0) {s t : ℤ}
    (h : ∀ i ∈ (p*q).coeff.support, s ≤ i ∧ i ≤ t) :
    (t ≤ s → MonoTerm p ∧ MonoTerm q) ∧ (t ≤ s+1 → MonoTerm p ∨ MonoTerm q) := by
  obtain ⟨hp,hq⟩ := mul_ne_zero_iff.mp hpq
  obtain ⟨a,b,ha,hb,hs⟩ := extremes hp
  obtain ⟨c,d,hc,hd,ht⟩ := extremes hq
  have low : a+c ∈ (p*q).coeff.support := by
    have hu : UniqueAdd p.coeff.support q.coeff.support a c := by
      intro i j hi hj hsum
      have := hs i hi
      have := ht j hj
      omega
    rw [Finsupp.mem_support_iff,coeff_mul_add_of_uniqueAdd hu]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp ha) (Finsupp.mem_support_iff.mp hc)
  have high : b+d ∈ (p*q).coeff.support := by
    have hu : UniqueAdd p.coeff.support q.coeff.support b d := by
      intro i j hi hj hsum
      have := hs i hi
      have := ht j hj
      omega
    rw [Finsupp.mem_support_iff,coeff_mul_add_of_uniqueAdd hu]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp hb) (Finsupp.mem_support_iff.mp hd)
  have h₁ := (h _ low).1
  have h₂ := (h _ high).2
  have hab := (hs _ ha).2
  have hcd := (ht _ hc).2
  have hp' (e : a = b) : MonoTerm p := one_term (k := a) (by rwa [← e] at hs)
  have hq' (e : c = d) : MonoTerm q := one_term (k := c) (by rwa [← e] at ht)
  constructor
  · exact fun _ => ⟨hp' (by omega),hq' (by omega)⟩
  intro _
  exact (show a = b ∨ c = d by omega).imp hp' hq'

theorem one_term_of_unit (hp : IsUnit p) : MonoTerm p := by
  obtain ⟨q,hq⟩ := hp.exists_right_inv
  apply (product_range (p := p) (q := q) (s := 0) (t := 0)
    (by rw [hq]; exact one_ne_zero) ?_).1 le_rfl |>.1
  intro i hi
  rw [hq,one_def,coeff_single] at hi
  have eq := mem_singleton.mp (Finsupp.support_single_subset hi)
  simp [eq]

omit [IsDomain R] in
theorem coeff_unit_of_single {k : ℤ} {a : R} (h : IsUnit (single k a : AddMonoidAlgebra R ℤ)) :
    IsUnit a := by
  obtain ⟨q,hq⟩ := h.exists_right_inv
  have he := congrArg (fun p : AddMonoidAlgebra R ℤ => p.coeff 0) hq
  simp only [coeff_single_mul_apply,one_def,coeff_single,Finsupp.single_eq_same] at he
  exact isUnit_iff_exists.mpr ⟨_,he,(mul_comm _ _).trans he⟩

theorem unit_shape {D : XY} (h : IsUnit D) :
    ∃ i j : ℤ, D = dot i j 1 ∨ D = -dot i j 1 := by
  obtain ⟨i,y,rfl⟩ := one_term_of_unit h
  have hy := coeff_unit_of_single h
  obtain ⟨j,z,rfl⟩ := one_term_of_unit hy
  have hz := coeff_unit_of_single hy
  refine ⟨i,j,?_⟩
  rcases Int.isUnit_iff.mp hz with rfl | rfl
  · exact .inl rfl
  exact .inr (by simp [dot])

end Diffraction.Direct

