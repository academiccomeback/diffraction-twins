import Diffraction.Enumeration.Manifest
import Diffraction.Enumeration.Normalize
import Diffraction.Enumeration.Bands

/-! From an arbitrary robust pair in its joint box to an actual entry in
the page-17 manifest. A planar shape is represented with depth one. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Enumeration.Manifest
open Routing Finset

abbrev Axis := Fin 3
def shape (w : Point Axis) : Shape := ⟨(w 0).toNat,(w 1).toNat,(w 2).toNat⟩
def lengths (v : Index Axis) : Shape := ⟨v 0+1,v 1+1,v 2+1⟩

private theorem axes3 (i : Axis) : i = 0 ∨ i = 1 ∨ i = 2 :=
  (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) i

theorem side_shape (w : Point Axis) (i : Axis) : side (shape w) i = (w i).toNat := by
  rcases axes3 i with rfl | rfl | rfl <;> rfl

theorem rows3 (w : Point Axis) : (rows 0 w).card = (w 1).toNat * (w 2).toNat := by
  rw [rows_card, show (univ : Finset Axis).erase 0 = {1,2} by decide]
  simp

variable {w : Point Axis} {A B : Routing.Mask Axis} {spatial : Bool} {lo hi : ℕ}
  {u v : Index Axis} {U V : Poly Axis Bit}

def Model (spatial : Bool) (w : Point Axis) : Prop :=
  if spatial then 2 ≤ w 2 ∧ w 2 ≤ w 1 else w 2 = 1

theorem member_shape (h : Robust 0 w A B) (kind : Model spatial w)
    (low : lo ≤ (shape w).volume) (high : (shape w).volume ≤ hi) :
    shape w ∈ boxes spatial lo hi := by
  let r := shape w
  have width : 4 ≤ r.width := h.shape.1
  have rows : 3 ≤ r.height * r.depth := by
    have := h.transverse
    rwa [rows3] at this
  have bound : 2*r.width ≤ (r.width-2)*(r.height*r.depth) := by
    have := h.shape.2
    rw [← rows_card,rows3] at this
    exact this
  have good : if spatial then 2 ≤ r.depth ∧ r.depth ≤ r.height else r.depth = 1 := by
    cases spatial <;> simp only [r,shape,Model,Bool.false_eq_true,↓reduceIte] at * <;> omega
  have height : 2 ≤ r.height := by
    split at good
    · omega
    · rw [good,Nat.mul_one] at rows
      omega
  have depth : 1 ≤ r.depth := by split at good <;> omega
  have volume : r.width * r.height * r.depth ≤ hi := high
  have maxW : r.width ≤ hi/3 := by
    rw [Nat.le_div_iff_mul_le (by decide)]
    exact le_trans (Nat.mul_le_mul_left _ rows) (by rwa [← Nat.mul_assoc])
  have maxH : r.height ≤ hi/r.width := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < r.width),Nat.mul_comm]
    have := Nat.mul_le_mul_left (r.width*r.height) depth
    rw [Nat.mul_one] at this
    omega
  rw [boxes,List.mem_filter,mem_grid,region,decide_eq_true_eq]
  refine ⟨⟨Nat.lt_succ_of_le maxW,?_,?_⟩,width,height,good,low,high,bound⟩
  · rw [if_pos width]
    exact Nat.lt_succ_of_le maxH
  · change r.depth < if spatial then r.height+1 else 2
    split <;> split at good <;> first | contradiction | omega

theorem member_axis (split : u+v = cap w) {i : Axis}
    (long : 3 ≤ u i ∨ 3 ≤ v i) : i ∈ axes (shape w) := by
  have eq := DFunLike.congr_fun split i
  rw [Finsupp.add_apply,cap_apply] at eq
  rw [axes,List.mem_filter,decide_eq_true_eq,side_shape]
  exact ⟨by rcases axes3 i with rfl | rfl | rfl <;> simp,by omega⟩

private theorem many_support (u : Index Axis) (many : 2 ≤ u.support.card) :
    (0 < u 0 ∧ 0 < u 1) ∨ (0 < u 0 ∧ 0 < u 2) ∨ (0 < u 1 ∧ 0 < u 2) := by
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp many
  rw [Finsupp.mem_support_iff] at hi hj
  rcases axes3 i with rfl | rfl | rfl <;>
    rcases axes3 j with rfl | rfl | rfl <;> first | contradiction | omega

theorem member_factors (h : Robust 0 w A B) (split : u+v = cap w)
    (width : 2 ≤ v 0) (hu : 2 ≤ u.support.card) (hv : 2 ≤ v.support.card) :
    lengths v ∈ factors (shape w) := by
  have eq (i : Axis) : u i + v i + 1 = (w i).toNat := by
    have e := DFunLike.congr_fun split i
    rw [Finsupp.add_apply,cap_apply] at e
    have := h.positive i
    omega
  have := eq 0
  have := eq 1
  have := eq 2
  have := many_support u hu
  have := many_support v hv
  rw [factors,List.mem_filter,mem_grid,multiple,decide_eq_true_eq]
  simp only [lengths,shape]
  omega

/-- These are exactly the two families of job labels. -/
def Assigned (w : Point Axis) (u v : Index Axis) : Prop :=
  (∃ i ∈ axes (shape w), Along i u ∨ Along i v) ∨
  (lengths v ∈ factors (shape w) ∧ 2 ≤ u.support.card ∧ 2 ≤ v.support.card)

theorem assignment (h : Robust 0 w A B) (split : u+v = cap w)
    (r : Restrictions 0 u v U V) : Assigned w u v := by
  rcases r.job with ⟨i,line,long⟩ | ⟨line,long⟩ | ⟨hu,hv⟩
  · exact .inl ⟨i,member_axis split (.inl long),.inl line⟩
  · exact .inl ⟨0,member_axis split (.inr long),.inr line⟩
  · exact .inr ⟨member_factors h split r.width hu hv,hu,hv⟩

/-- Mathematical coverage of the manifest, including simultaneous signed
and bit witnesses and the section grouping rules in both orientations. -/
theorem coverage (h : Robust 0 w A B) (tight : Joint w A B) (kind : Model spatial w)
    (low : lo ≤ (shape w).volume) (high : (shape w).volume ≤ hi) :
    shape w ∈ boxes spatial lo hi ∧ (A,B) ∈ outputs 0 w ∧
    ∃ u v U V, Assigned w u v ∧
      Factors (cap w) (code ℤ A) (code ℤ B) u v U V ∧
      Factors (cap w) (code Bit A) (code Bit B) u v (parity U) (parity V) ∧
      Restrictions 0 u v (parity U) (parity V) ∧
      (∀ s, Flat s v → Grouped (cap w) s (code ℤ A) (code ℤ B)) ∧
      (∀ s, Flat s u → Grouped (cap w) s (code ℤ A) (code ℤ (inverted w B))) := by
  have p := h.problem tight
  obtain ⟨u,v,U,V,f,_,_,_,_,fp,r⟩ := signed_and_parity p
  exact ⟨member_shape h kind low high,covered p,u,v,U,V,assignment h fp.split r,f,fp,r,
    p.section_jobs f⟩

end Diffraction.Enumeration.Manifest
