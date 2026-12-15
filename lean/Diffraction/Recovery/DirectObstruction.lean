import Diffraction.Recovery.DirectGcd

/-!
# Why no aligned direct sum realizes the area-54 pair

The argument permits all Laurent translations. A common unit leaves a
central inversion, impossible at the extreme sites of the two masks.
A nonunit common factor leaves the signed residual V up to translation
and sign, which cannot represent a set.
-/

set_option autoImplicit false
noncomputable section
namespace Diffraction.Direct
open General AddMonoidAlgebra Finset

theorem V_positive : atXY V 0 0 = 1 := by
  norm_num [V,H,alt,Y₁,atXY,one_def,single_pow,Finsupp.single_apply]

theorem V_negative : atXY V 0 1 = -1 := by
  norm_num [V,H,alt,Y₁,atXY,one_def,single_pow,Finsupp.single_apply]
  rw [one_def]
  norm_num [Finsupp.single_apply]

theorem corner_A : atXY A 0 0 = 1 ∧ atXY A 5 0 = 1 ∧ atXY A 0 8 = 1 := by
  simp only [← plane_a,image_at,pa_marks]
  decide +kernel

theorem corner_B : atXY B 5 8 = 0 := by
  rw [← plane_b,image_at,pb_marks]
  decide +kernel

theorem no_inverse (x y : ℤ) : B ≠ dot x y 1 * turn A := by
  intro h
  have hf (i j : ℤ) (ha : atXY A i j = 1) :
      0 ≤ x-i ∧ x-i < 6 ∧ 0 ≤ y-j ∧ y-j < 9 := by
    have hb : InBox 6 9 B := plane_b ▸ image_box (w := 6) (by decide) 9 pb
    apply hb
    rw [h,Family.shift,atXY_turn,show -(x-i-x) = i by ring,
      show -(y-j-y) = j by ring,ha]
    decide
  obtain ⟨ho,hs,ht⟩ := corner_A
  have h₀ := hf _ _ ho
  have h₁ := hf _ _ hs
  have h₂ := hf _ _ ht
  obtain ⟨rfl,rfl⟩ : x = 5 ∧ y = 8 := by omega
  have he := corner_B
  rw [h,Family.shift,atXY_turn,sub_self,sub_self,neg_zero,ho] at he
  contradiction

theorem unit_turn {D : XY} (hu : IsUnit D) :
    ∃ x y : ℤ, D = dot x y 1 * turn D := by
  obtain ⟨i,j,h⟩ := unit_shape hu
  refine ⟨i+i,j+j,?_⟩
  have he : dot (i+i) (j+j) 1 * turn (dot i j 1) = dot i j 1 := by
    rw [dot_turn,dot_mul,add_neg_cancel_right,add_neg_cancel_right,mul_one]
  rcases h with h|h
  · rw [h,he]
  rw [h,map_neg]
  calc
    _ = -(dot (i+i) (j+j) 1 * turn (dot i j 1)) := congrArg Neg.neg he.symm
    _ = _ := by ring

def Nonnegative (p : XY) := ∀ i j, 0 ≤ atXY p i j

theorem no_positive_residual {u p : XY} (hu : IsUnit u) (hp : Nonnegative p)
    (he : V = u*p) : False := by
  obtain ⟨i,j,h⟩ := unit_shape hu
  rcases h with h | h
  · have hn := V_negative
    rw [he,h,Family.shift] at hn
    exact (by omega : ¬ 0 ≤ (-1:ℤ)) (hn ▸ hp (0-i) (1-j))
  have hn := V_positive
  rw [he,h,show (-dot i j 1)*p = -(dot i j 1*p) by ring,atXY_neg,Family.shift] at hn
  have := hp (0-i) (0-j)
  omega

/-- Even allowing an arbitrary common Laurent factor and a merely
nonnegative residual, the two factorizations cannot hold. -/
theorem obstruction {D T : XY} {x y : ℤ} (ht : Nonnegative T)
    (ha : A = D*T) (hb : B = dot x y 1 * (D*turn T)) : False := by
  have hd : D ∣ B := by
    rw [hb]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  rcases common_factor ⟨T,ha⟩ hd with hu | ⟨u,hu⟩
  · obtain ⟨i,j,hi⟩ := unit_turn hu
    apply no_inverse (x+i) (y+j)
    calc
      B = dot x y 1 * (D*turn T) := hb
      _ = dot x y 1 * ((dot i j 1*turn D)*turn T) := by
        rw [← hi]
      _ = dot (x+i) (y+j) 1 * turn A := by
        rw [ha,map_mul,← mul_assoc,← mul_assoc,dot_mul,mul_one,mul_assoc]
  rw [← hu, A, mul_assoc] at ha
  exact no_positive_residual u.isUnit ht (mul_left_cancel₀ U_ne ha)

end Diffraction.Direct

