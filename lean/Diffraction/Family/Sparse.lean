import Diffraction.Family.Cycle

/-! The sparse polynomial has two endpoints. At most two interior positions
remain after applying the row-profile restrictions. -/

set_option autoImplicit false
noncomputable section
namespace Diffraction.Family.Packed
open Polynomial Finset

private theorem two_ends {f : F} {d t : ℕ} (hd : 0 < d) (he : f.natDegree = d)
    (hf : weight f = t) (hl : f.coeff 0 ≠ 0) (hh : f.coeff d ≠ 0) :
    ∃ l : Finset ℕ, l.card+2=t ∧ (∀ i ∈ l, 0 < i ∧ i < d) ∧ f=X^d+1+∑ i ∈ l,X^i := by
  let l := (f.support.erase d).erase 0
  have h₀ := mem_support_iff.mpr hl
  have h₁ := mem_support_iff.mpr hh
  have h₂ : 0 ∈ f.support.erase d := mem_erase.mpr ⟨by omega,h₀⟩
  have val : f = ∑ i ∈ f.support, X^i := by
    refine (as_sum_support_C_mul_X_pow f).trans (sum_congr rfl ?_)
    intro i hi
    have e := (val_two _).resolve_left (mem_support_iff.mp hi)
    rw [e,map_one,one_mul]
  refine ⟨l,?_,?_,?_⟩
  · have e₁ := card_erase_add_one h₁
    have e₂ := card_erase_add_one h₂
    unfold l
    unfold weight at hf
    omega
  · intro i hi
    obtain ⟨hne,hi'⟩ := mem_erase.mp hi
    obtain ⟨hne',hi''⟩ := mem_erase.mp hi'
    have := le_natDegree_of_ne_zero (mem_support_iff.mp hi'')
    omega
  · rw [← add_sum_erase _ (fun i => (X:F)^i) h₁, ← add_sum_erase _ (fun i => (X:F)^i) h₂] at val
    rw [pow_zero, ← add_assoc] at val
    exact val

private theorem middle_pair {l : Finset ℕ} (hl : l.card=2) :
    ∃ j k : ℕ, j<k ∧ l={j,k} := by
  obtain ⟨j,k,hjk,e⟩ := card_eq_two.mp hl
  rcases lt_or_gt_of_ne hjk with h|h
  · exact ⟨j,k,h,e⟩
  · exact ⟨k,j,h,e.trans (pair_comm _ _)⟩

namespace Aligned
variable {s : State} {w g t : ℕ} {u v : F} (h : Aligned s u v)
include h

private theorem three_ok (hs : s.Fits w g 3) (all : Band Trinom 6 82)
    {j : ℕ} (hj : 0<j) (hj' : 2*j ≤ u.natDegree+v.natDegree)
    (he : sparse u v=X^(u.natDegree+v.natDegree)+1+X^j) :
    matchRows w g s.rows := by
  have hw := h.first_weight
  rw [hs.oddP] at hw
  have hg := hs.profile.gpos
  have hd := h.degrees.trans hs.bound
  refine h.record (j := j) (k := 0) hs (by omega) ?_ (all _ (by omega) (by omega) _ hj (by omega))
  simp only [he, code_add, code_xpow, code_one, target, show 3 ≥ 3 by decide,
    show ¬3 ≥ 4 by decide, if_true, if_false, Nat.xor_zero]

theorem few (hs : s.Fits w g t) (bins : Band Binom 5 82) (tris : Band Trinom 6 82)
    (ht : t < 4) : matchRows w g s.rows := by
  have hw := h.first_weight
  rw [hs.oddP] at hw
  have hg := hs.profile.gpos
  have hd := h.degrees.trans hs.bound
  obtain ⟨l,hl,hi,e⟩ := two_ends (by omega) h.sparse_degree
    (h.weights.2.symm.trans hs.oddT) h.sparse_low h.sparse_high
  rcases (show t=2 ∨ t=3 by omega) with ht₂|ht₃
  · subst ht₂
    have hem : l=∅ := card_eq_zero.mp (by omega)
    rw [hem,sum_empty,add_zero] at e
    refine h.record (j := 0) (k := 0) hs (fun _ => e.trans (add_comm _ _)) ?_
      (bins _ (by omega) (by omega))
    simp [e,code_add,target]
  · subst ht₃
    obtain ⟨j,hj⟩ := card_eq_one.mp (show l.card=1 by omega)
    rw [hj, sum_singleton] at e
    obtain ⟨hj₁,hj₂⟩ := hi j (by simp [hj])
    by_cases hk : 2*j ≤ u.natDegree+v.natDegree
    · exact h.three_ok hs tris hj₁ hk e
    · apply hs.fromRev
      apply h.reversed.three_ok hs.reversed tris (j := u.natDegree+v.natDegree-j) (by omega)
      · rw [refl_deg h.hu,refl_deg h.hv]
        omega
      · rw [h.sparse_reversed,e,reflect_add,reflect_add,reflect_one,reflect_monomial,
          revAt_le le_rfl,Nat.sub_self,pow_zero,add_comm 1,reflect_monomial,
          revAt_le hj₂.le,refl_deg h.hu,refl_deg h.hv]

