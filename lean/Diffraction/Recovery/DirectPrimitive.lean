import Diffraction.Recovery.DirectMasks

/-!
# Primitivity and irreducibility for the area-54 pair

A one-column common divisor can only contribute a Laurent unit, because
the two central coefficients of the first mask are J₅ and J₄, and
J₅ − y J₄ = 1. The factor U itself occupies two consecutive columns.
-/

set_option autoImplicit false
noncomputable section
namespace Diffraction.Direct
open General AddMonoidAlgebra Finset

theorem primitive : J₅ - Y₁ * J₄ = 1 := by
  unfold J₅ J₄
  ring

theorem column₂ : A.coeff 2 = J₅ := by
  norm_num [A,U,V,H,add_mul,mul_add,single_mul_single,Finsupp.single_apply]

theorem column₃ : A.coeff 3 = J₄ := by
  norm_num [A,U,V,H,add_mul,mul_add,single_mul_single,Finsupp.single_apply]

theorem U₀ : U.coeff 0 = J₅ := by simp [U]
theorem U₁ : U.coeff 1 = J₄ := by simp [U]

theorem J₅_ne : J₅ ≠ 0 := by
  intro h
  have he := congrArg (fun p : Y => p.coeff 0) h
  norm_num [J₅,J₄,Y₁,single_pow,one_def,Finsupp.single_apply] at he

theorem J₄_ne : J₄ ≠ 0 := by
  intro h
  have he := congrArg (fun p : Y => p.coeff 0) h
  norm_num [J₄,Y₁,single_pow,one_def,Finsupp.single_apply] at he

theorem U_ne : U ≠ 0 := fun h => J₅_ne (U₀.symm.trans (by rw [h]; rfl))

theorem U_support (i : ℤ) (hi : i ∈ U.coeff.support) : 0 ≤ i ∧ i ≤ 1 := by
  rw [U,coeff_add] at hi
  rcases mem_union.mp (Finsupp.support_add hi) with hi|hi <;>
    rw [coeff_single] at hi <;>
    have := mem_singleton.mp (Finsupp.support_single_subset hi) <;> omega

theorem U_nonunit : ¬ IsUnit U := by
  intro hu
  obtain ⟨i,q,he⟩ := one_term_of_unit hu
  have h0 : U.coeff 0 ≠ 0 := by rw [U₀]; exact J₅_ne
  have h1 : U.coeff 1 ≠ 0 := by rw [U₁]; exact J₄_ne
  rw [he,coeff_single,Finsupp.single_apply] at h0 h1
  split_ifs at h0 h1 <;> simp_all

theorem one_column_unit {p : XY} (hp : MonoTerm p) (hd : p ∣ A) : IsUnit p := by
  obtain ⟨i,a,rfl⟩ := hp
  obtain ⟨q,hq⟩ := hd
  have hdiv (j : ℤ) : a ∣ A.coeff j := by
    rw [hq,coeff_single_mul_apply]
    exact dvd_mul_right _ _
  have hu : IsUnit a := by
    have h₅ := hdiv 2
    have h₄ := hdiv 3
    rw [column₂] at h₅
    rw [column₃] at h₄
    apply isUnit_of_dvd_one
    rw [← primitive]
    exact dvd_sub h₅ (dvd_mul_of_dvd_right h₄ _)
  obtain ⟨b,hb⟩ := hu.exists_right_inv
  apply isUnit_of_dvd_one
  refine ⟨single (-i) b,?_⟩
  rw [single_mul_single,add_neg_cancel,hb,one_def]

theorem U_irreducible : Irreducible U := by
  refine irreducible_iff.mpr ⟨U_nonunit,?_⟩
  intro p q h
  have hp : p ∣ A := by rw [A,h]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hq : q ∣ A := by rw [A,h]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hn := (product_range (p := p) (q := q) (s := 0) (t := 1)
    (by rw [← h];exact U_ne) (by rw [← h]; exact U_support)).2 (by decide)
  exact hn.imp (fun h => one_column_unit h hp) (fun h => one_column_unit h hq)

end Diffraction.Direct

