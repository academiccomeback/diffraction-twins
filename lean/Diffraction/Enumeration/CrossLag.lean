import Diffraction.Enumeration.Overlap

/-! Extraction of restricted integer cross-correlations from the exact
signed factors. This is stronger than checking single sections only. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Enumeration.Matrix
open Manifest Routing Grid MvPolynomial Finset

variable {s c p q : Shape} {A B : Routing.Mask Axis} {t w : Point Axis}
  {u v : Index Axis} {U V : Poly Axis ℤ}

theorem read_cross (ha : A ⊆ box w) (hb : B ⊆ box w) (valid : ∀ j, 0 ≤ w j-1+t j) :
    coeff (lagIndex w t) (code ℤ A * rev (cap w) (code ℤ B)) = (crossCount A B t : ℤ) := by
  rw [crossCount,card_filter,Nat.cast_sum,sum_product,code,code,map_sum,sum_mul,coeff_sum]
  apply sum_congr rfl
  intro p hp
  rw [mul_sum,coeff_sum]
  apply sum_congr rfl
  intro q hq
  have eq : index p + (cap w-index q) = lagIndex w t ↔ t = p-q := by
    constructor
    · intro e
      funext j
      have ej := DFunLike.congr_fun e j
      have := valid j
      have := mem_box.mp (ha hp) j
      have := mem_box.mp (hb hq) j
      simp only [lagIndex,Finsupp.add_apply,Finsupp.tsub_apply,index_apply,cap_apply] at ej
      rw [Pi.sub_apply]
      omega
    · rintro rfl
      ext j
      have := mem_box.mp (ha hp) j
      have := mem_box.mp (hb hq) j
      simp only [lagIndex,Finsupp.add_apply,Finsupp.tsub_apply,index_apply,cap_apply,Pi.sub_apply]
      omega
  rw [rev_term,monomial_mul,coeff_monomial]
  simp only [eq,one_mul,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]


theorem WindowOK.coefficient (g : WindowOK s c p q) (ha : A ⊆ box (dims s)) :
    coeff (lagIndex (dims s) (dims p-dims q))
      (slice (clips c) (tag p) (code ℤ A) * rev (cap (dims s))
      (slice (clips c) (tag q) (code ℤ A))) = (hits s c p q A : ℤ) := by
  have valid (j : Axis) : 0 ≤ dims s j - 1 + (dims p-dims q) j := by
    have := mem_box.mp g.first j
    have := mem_box.mp g.last j
    rw [Pi.sub_apply]
    omega
  rw [g.hits_eq ha,slice_code,slice_code,read_cross ((filter_subset _ _).trans ha)
    ((filter_subset _ _).trans ha) valid]
  rfl

theorem WindowOK.equal (g : WindowOK s c p q)
    (ha : A ⊆ box (dims s)) (hb : B ⊆ box (dims s))
    (h : Factors (cap (dims s)) (code ℤ A) (code ℤ B) u v U V)
    (flat : Flat (clips c) v) : hits s c p q A = hits s c p q B := by
  apply Int.ofNat_inj.mp
  rw [← g.coefficient ha,← g.coefficient hb]
  have l := h.sections flat (tag p)
  have r := h.sections flat (tag q)
  rw [r.flipped.1,r.flipped.2,l.first,l.second]
  congr 1
  ring

theorem WindowOK.rotated (g : WindowOK s c p q)
    (ha : A ⊆ box (dims s)) (hb : B ⊆ box (dims s))
    (h : Factors (cap (dims s)) (code ℤ A) (code ℤ B) u v U V)
    (flat : Flat (clips c) u) : hits s c p q A = hits s c p q (inverted (dims s) B) := by
  have rot := h.other_orientation
  rw [← code_inverted ℤ hb] at rot
  exact g.equal ha (inverted_inside hb) rot flat

end Diffraction.Enumeration.Matrix
