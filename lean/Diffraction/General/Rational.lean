import Diffraction.General.Horizontal
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer

set_option autoImplicit false
noncomputable section
namespace Diffraction.General
open AddMonoidAlgebra Finset
open scoped Pointwise

/-! The horizontal property on p. 22 is stated over ℚ(y). Its
coefficient field is the fraction field of ℤ[y,y⁻¹]. Clearing a single
denominator for *both* inputs also preserves the support of the output. -/
open scoped nonZeroDivisors
namespace RationalColumns

abbrev K := FractionRing Y
abbrev X := AddMonoidAlgebra K ℤ

def embed : XY →+* X := mapRingHom ℤ (algebraMap Y K)

theorem support_embed (p : XY) : (embed p).coeff.support = Columns p := by
  ext j
  simp only [Columns, embed, Finsupp.mem_support_iff, coeff_mapRingHom]
  exact not_congr ((map_eq_zero_iff (algebraMap Y K) (IsFractionRing.injective Y K)))

theorem support_scaled {a : K} (ha : a ≠ 0) {q : X} {p : XY}
    (h : embed p = a • q) : Columns p = q.coeff.support := by
  rw [← support_embed, h, coeff_smul, Finsupp.support_smul_eq ha]

theorem clear_one (a : K) (q : X)
    (h : ∀ j ∈ q.coeff.support, ∃ c : Y, algebraMap Y K c = a * q.coeff j) :
    ∃ p : XY, embed p = a • q := by
  have allj (j : ℤ) : ∃ c : Y, algebraMap Y K c = a * q.coeff j := by
    by_cases hj : j ∈ q.coeff.support
    · exact h j hj
    · refine ⟨0,?_⟩
      rw [Finsupp.notMem_support_iff.mp hj, mul_zero, map_zero]
  choose f hf using allj
  have hf' (j : ℤ) (hj : f j ≠ 0) : j ∈ q.coeff.support := by
    contrapose! hj
    apply IsFractionRing.injective Y K
    rw [hf, Finsupp.notMem_support_iff.mp hj, mul_zero, map_zero]
  refine ⟨ofCoeff (Finsupp.onFinset q.coeff.support f hf'),?_⟩
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  rw [embed, coeff_mapRingHom, coeff_smul, Finsupp.smul_apply, smul_eq_mul]
  exact hf i

theorem clear_pair (u v : X) :
    ∃ (a : K) (p q : XY), a ≠ 0 ∧ embed p = a • u ∧ embed q = a • v := by
  classical
  let s := u.coeff.support.disjSum v.coeff.support
  let f := Sum.elim (fun j => u.coeff j) (fun j => v.coeff j)
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples (Y⁰) s f
  let a := algebraMap Y K (b : Y)
  have h (i) (hi : i ∈ s) : ∃ c : Y, algebraMap Y K c = a * f i := by
    have hz := hb i hi
    rw [Algebra.smul_def] at hz
    exact hz
  obtain ⟨p,hp⟩ := clear_one a u (fun i hi => h (.inl i) (by simpa [s] using hi))
  obtain ⟨q,hq⟩ := clear_one a v (fun i hi => h (.inr i) (by simpa [s] using hi))
  exact ⟨a,p,q,(IsLocalization.map_units K b).ne_zero,hp,hq⟩

end RationalColumns

namespace RationalColumns

variable {n k : ℕ} {d : Word n}

def FieldGood (k : ℕ) (d : Word n) : Prop :=
  ∀ u v : X, (u ≠ 0 ∨ v ≠ 0) →
    u.coeff.support.card + v.coeff.support.card ≤ 24*k →
    (∀ i ∈ u.coeff.support, -11 ≤ i ∧ i ≤ 12*(n:ℤ)-1) →
    (∀ i ∈ v.coeff.support, -11 ≤ i ∧ i ≤ 12*(n:ℤ)-1) →
    k < (embed (horizR d)*u + embed (horiz d)*v).coeff.support.card

theorem embed_ne_zero {p : XY} (ht : p ≠ 0) : embed p ≠ 0 := by
  intro h
  have hz := support_embed p
  rw [h, coeff_zero, Finsupp.support_zero] at hz
  exact ht (AddMonoidAlgebra.ext (Finsupp.support_eq_empty.mp hz.symm))

/-- A sparse counterexample over the fraction field exists exactly when
there is one over the integral Laurent ring used in the mask proof. -/
theorem field_iff : FieldGood k d ↔ HGood k d := by
  constructor
  · intro h u v nz hcard hu hv
    rw [← support_embed, map_add, map_mul, map_mul]
    apply h _ _ (nz.imp embed_ne_zero embed_ne_zero)
    · rwa [support_embed, support_embed]
    · rwa [support_embed]
    · rwa [support_embed]
  · intro h u v nz hcard hu hv
    obtain ⟨a,p,q,ha,hp,hq⟩ := clear_pair u v
    have hz : p ≠ 0 ∨ q ≠ 0 := by
      contrapose! nz
      rw [nz.1, map_zero] at hp
      rw [nz.2, map_zero] at hq
      exact ⟨(smul_eq_zero.mp hp.symm).resolve_left ha,(smul_eq_zero.mp hq.symm).resolve_left ha⟩
    have hout : embed (horizR d*p + horiz d*q) =
        a • (embed (horizR d)*u + embed (horiz d)*v) := by
      rw [map_add, map_mul, map_mul, hp, hq, mul_smul_comm, mul_smul_comm, smul_add]
    rw [← support_scaled ha hout]
    exact h p q hz (by rwa [support_scaled ha hp, support_scaled ha hq])
      (by rwa [support_scaled ha hp]) (by rwa [support_scaled ha hq])

theorem exists_field_good (k : ℕ) (hk : 0 < k) :
    ∃ d : Word (1024*k), Ends d false ∧ FieldGood k d := by
  obtain ⟨d,he,h⟩ := horizontal_exists k hk
  exact ⟨d,he,field_iff.mpr h⟩

theorem failure (k : ℕ) (hk : 0 < k) (S : Finset (Word (1024*k)))
    (fail : ∀ d ∈ S, ¬ FieldGood k d) : S.card ≤ 2^(837*k) :=
  horizontal_failure k hk S (fun d hd h => fail d hd (field_iff.mpr h))

end RationalColumns
end Diffraction.General
