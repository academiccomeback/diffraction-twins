import Diffraction.Recovery.Crossing

/-!
# Size and support of single-edit correlation differences
-/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Recovery
open AddMonoidAlgebra Finset
open Diffraction.Routing (box mem_box)

variable {D : Type*} {a b : Mask D}

@[simp] theorem invert_invert (a : Mask D) : invert (invert a) = a := by
  apply AddMonoidAlgebra.ext
  ext z
  simp

@[simp] theorem invert_correlation (a : Mask D) : invert (correlation a) = correlation a := by
  rw [correlation,map_mul,invert_invert,mul_comm]

theorem Binary.editSign_int (ha : Binary a) (x : Site D) :
    ∃ n : ℤ, editSign a x = n ∧ (n = 1 ∨ n = -1) := by
  rcases ha x with he | he
  · exact ⟨1,by simp [editSign,he],Or.inl rfl⟩
  exact ⟨-1,by norm_num [editSign,he],Or.inr rfl⟩

theorem Binary.coeff_int (ha : Binary a) (x : Site D) :
    ∃ n : ℤ, a.coeff x = n ∧ (n = 0 ∨ n = 1) := by
  rcases ha x with he | he
  · exact ⟨0,by simp [he],Or.inl rfl⟩
  exact ⟨1,by simp [he],Or.inr rfl⟩

/-- At most two ordered pairs can change at the same lag. -/
theorem Binary.toggle_change (ha : Binary a) (x u : Site D) :
    ∃ n : ℤ, (correlation (Recovery.toggle a x)).coeff u = (correlation a).coeff u + n ∧ |n| ≤ 2 := by
  obtain ⟨t,ht,hs⟩ := ha.editSign_int x
  by_cases hz : u = 0
  · subst u
    exact ⟨t,by rw [correlation_toggle_zero,ht],abs_le.mpr (by omega)⟩
  obtain ⟨l,hl,hl'⟩ := ha.coeff_int (u+x)
  obtain ⟨r,hr,hr'⟩ := ha.coeff_int (x-u)
  refine ⟨t*(l+r),?_,abs_le.mpr (by rcases hs with rfl | rfl <;> omega)⟩
  rw [correlation,Recovery.toggle,map_add,invert_single,add_mul,mul_add,mul_add,
    coeff_add,Finsupp.add_apply,coeff_add,Finsupp.add_apply,
    coeff_add,Finsupp.add_apply, coeff_mul_single_apply,coeff_single_mul_apply,
    single_mul_single, add_neg_cancel, coeff_single, Finsupp.single_eq_of_ne hz,
    invert_coeff,neg_add,neg_neg,← sub_eq_add_neg,hl,hr,ht,correlation]
  push_cast
  ring

/-- Two edited homometric masks differ by at most four at any one lag. -/
theorem difference_bound (ha : Binary a) (hb : Binary b) (h : correlation a = correlation b)
    (x y u : Site D) :
    ∃ n : ℤ, (correlation (Recovery.toggle a x) - correlation (toggle b y)).coeff u = n ∧ |n| ≤ 4 := by
  obtain ⟨m,hm,h₁⟩ := ha.toggle_change x u
  obtain ⟨n,hn,h₂⟩ := hb.toggle_change y u
  rw [abs_le] at h₁ h₂
  refine ⟨m-n,?_,abs_le.mpr (by omega)⟩
  rw [coeff_sub,Finsupp.sub_apply,hm,hn,h,Int.cast_sub]
  ring

def SignedRange (w z : Site D) : Prop := ∀ i, -w i < z i ∧ z i < w i

variable [Fintype D] [DecidableEq D] {w z : Site D} {A : Routing.Mask D}

theorem toggle_inside (ha : A ⊆ box w) {x : Site D} (hx : x ∈ box w) :
    (toggle (sites A) x).coeff.support ⊆ box w := by
  intro p hp
  by_cases he : p = x
  · exact he.symm ▸ hx
  rw [Finsupp.mem_support_iff,toggle_away _ he, ← Finsupp.mem_support_iff,sites_support] at hp
  exact ha hp

theorem lag_inside (ha : a.coeff.support ⊆ box w) (hz : (correlation a).coeff z ≠ 0) :
    SignedRange w z := by
  rw [correlation, coeff_mul_apply_left, Finsupp.sum] at hz
  obtain ⟨t,ht,he⟩ := exists_ne_zero_of_sum_ne_zero hz
  have hne := right_ne_zero_of_mul he
  rw [invert_coeff,neg_add,neg_neg] at hne
  intro i
  have h₁ := mem_box.mp (ha ht) i
  have h₂ := mem_box.mp (ha (Finsupp.mem_support_iff.mpr hne)) i
  simp only [Pi.add_apply,Pi.neg_apply] at h₂
  omega

theorem difference_inside (ha : a.coeff.support ⊆ box w) (hb : b.coeff.support ⊆ box w)
    (hz : z ∈ (correlation a - correlation b).coeff.support) :
    SignedRange w z := by
  rw [Finsupp.mem_support_iff,coeff_sub,Finsupp.sub_apply] at hz
  by_cases he : (correlation a).coeff z = 0
  · apply lag_inside hb
    intro he'
    exact hz (by rw [he,he',sub_zero])
  exact lag_inside ha he

end Diffraction.Recovery
