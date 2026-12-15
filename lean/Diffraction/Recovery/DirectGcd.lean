import Diffraction.Recovery.DirectPrimitive

/-!
# The greatest common Laurent divisor of the two area-54 masks

The difference of the residual factors occupies column 2. Hence the
difference of the masks occupies only columns 2 and 3. Either a common
divisor is a single column, or its cofactor in the difference is.
In the latter case the identity J₅ − y J₄ = 1 reconstructs the associate
of U from just two columns of that divisor.
-/

set_option autoImplicit false
noncomputable section
namespace Diffraction.Direct
open General AddMonoidAlgebra Finset

def Z : Y := Y₁^4-1

theorem Z_ne : Z ≠ 0 := by
  intro h
  have hz := congrArg (fun p : Y => p.coeff 4) h
  norm_num [Z,Y₁,single_pow,one_def,Finsupp.single_apply] at hz
  rw [one_def] at hz
  norm_num [Finsupp.single_apply] at hz

theorem residual_diff : Vr - V = single 2 Z := by
  rw [V,Vr,Z,single_sub,add_sub_add_left_eq_sub]

theorem residual_diff_ne : Vr-V ≠ 0 := by
  rw [residual_diff]
  simp [Z_ne]

theorem residual_coprime : IsRelPrime V Vr := by
  intro d ha hb
  obtain ⟨q,hq⟩ := dvd_sub hb ha
  have hs : ∀ i ∈ (d*q).coeff.support, 2 ≤ i ∧ i ≤ 2 := by
    intro i hi
    rw [← hq,residual_diff,coeff_single] at hi
    have := mem_singleton.mp (Finsupp.support_single_subset hi)
    omega
  have hn : d*q ≠ 0 := hq ▸ residual_diff_ne
  exact one_column_unit ((product_range hn hs).1 le_rfl).1 (dvd_mul_of_dvd_right ha U)

theorem mask_diff : B - A = U * single 2 Z := by
  rw [A,B,← mul_sub,residual_diff]

theorem mask_diff_ne : B - A ≠ 0 := by
  rw [mask_diff,← residual_diff]
  exact mul_ne_zero U_ne residual_diff_ne

theorem diff_support (i : ℤ) (hi : i ∈ (B-A).coeff.support) : 2 ≤ i ∧ i ≤ 3 := by
  rw [mask_diff] at hi
  obtain ⟨a,ha,b,hb,e⟩ := mem_add.mp (support_coeff_mul_subset _ _ hi)
  have := U_support a ha
  rw [coeff_single] at hb
  have := mem_singleton.mp (Finsupp.support_single_subset hb)
  omega

theorem diff_column₂ : (B-A).coeff 2 = J₅*Z := by
  rw [mask_diff,coeff_mul_single_apply,add_neg_cancel,U₀]

theorem diff_column₃ : (B-A).coeff 3 = J₄*Z := by
  rw [mask_diff,coeff_mul_single_apply,show (3:ℤ) + -2 = 1 by decide,U₁]

theorem single_cofactor {D : XY} {k : ℤ} {q : Y} (ha : D ∣ A)
    (hd : B-A = D*single k q) : Associated U D := by
  let r := D.coeff (2 + -k) - Y₁ * D.coeff (3 + -k)
  have h₂ := diff_column₂
  have h₃ := diff_column₃
  rw [hd,coeff_mul_single_apply] at h₂ h₃
  have hz : r*q = Z := by
    unfold r
    rw [sub_mul,mul_assoc,h₂,h₃,← mul_assoc,← sub_mul,primitive,one_mul]
  have hq : (single k q : XY) ≠ 0 := by
    intro h
    exact mask_diff_ne (by rw [hd,h,mul_zero])
  have he : D = U * single (2-k) r := by
    apply mul_right_cancel₀ hq
    rw [← hd,mask_diff,mul_assoc,single_mul_single,hz,sub_add_cancel]
  have hm : (single (2-k) r : XY) ∣ A := by
    rw [he] at ha
    exact dvd_trans (dvd_mul_left _ _) ha
  have hu := one_column_unit ⟨2-k,r,rfl⟩ hm
  rw [he]
  exact associated_mul_unit_right _ _ hu

theorem common_factor {D : XY} (ha : D ∣ A) (hb : D ∣ B) :
    IsUnit D ∨ Associated U D := by
  obtain ⟨q,hq⟩ := dvd_sub hb ha
  have hs := product_range (s := 2) (t := 3) (p := D) (q := q)
    (by rw [← hq]; exact mask_diff_ne) (by rw [← hq]; exact diff_support)
  rcases hs.2 (by decide) with h | ⟨k,r,rfl⟩
  · exact .inl (one_column_unit h ha)
  exact .inr (single_cofactor ha hq)

/-- Universal property of the gcd, stated without choosing a normalization
of units. In the Laurent ring a unit allows a signed translation. -/
theorem plane_gcd :
    Irreducible U ∧ IsRelPrime V Vr ∧ U ∣ image 6 9 pa ∧ U ∣ image 6 9 pb ∧
    ∀ D : XY, D ∣ image 6 9 pa → D ∣ image 6 9 pb → D ∣ U := by
  rw [plane_a,plane_b]
  exact ⟨U_irreducible,residual_coprime,⟨V,rfl⟩,⟨Vr,rfl⟩,fun _ ha hb =>
    U_irreducible.dvd_iff.mpr (common_factor ha hb)⟩

end Diffraction.Direct

