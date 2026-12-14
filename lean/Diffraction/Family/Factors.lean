import Diffraction.Family.Rows

/-! Resolving the reciprocal ambiguity for height three. The population
of the middle row excludes a common or residual factor of height one. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Family.Three
open General Finset Polynomial
variable {w g : ℕ} {p q : XY}

def lin (a b : R) : S := C a + C b * X

theorem lin_mul (u v a b : R) : lin u v * lin a b = tri (u*a) (u*b+v*a) (v*b) := by
  simp only [lin,tri,map_add,map_mul]
  ring

private theorem as_lin (f : S) (h : f.natDegree = 1) : f = lin (f.coeff 0) (f.coeff 1) := by
  simpa [h,sum_range_succ,lin] using f.as_sum_range_C_mul_X_pow

theorem reflect_one_eval (a : R) {n : ℕ} (h : a.natDegree ≤ n) :
    eval 1 (reflect n a) = eval 1 a := by
  let _ : Invertible (1 : ℤ) := invertibleOne
  simpa [invOf_one] using eval₂_reflect_mul_pow (RingHom.id ℤ) 1 n a h

theorem pos_outer (a : Admissible w g p q) (hg : 0 < g) :
    0 < pop w p 0 ∧ 0 < pop w p 2 ∧ 0 < pop w q 0 ∧ 0 < pop w q 2 := by
  obtain ⟨_,_,e,f⟩ := projected a hg
  have t := pop_missing a hg 0
  have b := pop_missing a hg 2
  have hp : 0 < pop w p 0 * pop w p 2 := by
    rw [f]
    exact mul_pos (by omega) (by omega)
  have := pop_nonneg a.binaryA w 0
  have := pop_nonneg a.binaryA w 2
  have h₀ := left_ne_zero_of_mul hp.ne'
  have h₂ := right_ne_zero_of_mul hp.ne'
  omega

private theorem tri_deg {a b c : R} (h : 0 < eval 1 c) : (tri a b c).natDegree = 2 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [tri_coeff]
    split_ifs <;> first | rfl | omega
  · rw [tri_two]
    intro e
    simp [e] at h

private def total (f : S) := eval 1 (f.coeff 0) + eval 1 (f.coeff 1) + eval 1 (f.coeff 2)
private def middle (f : S) := eval 1 (f.coeff 1)

private theorem unequal_middle {A B k a b : S} (ea : k*a = A) (eb : k*b = B)
    (da : a.natDegree = 0) (db : b.natDegree = 0)
    (eq : total A = total B) (nz : 0 < total A) (ne : middle A ≠ middle B) : False := by
  have same : total A * middle B = total B * middle A := by
    rw [← ea,← eb,eq_C_of_natDegree_eq_zero da,eq_C_of_natDegree_eq_zero db]
    simp only [total,middle,coeff_mul_C,eval_mul]
    ring
  rw [← eq] at same
  exact ne (mul_left_cancel₀ nz.ne' same.symm)

private theorem split_deg (a : Admissible w g p q) (hg : 0 < g)
    {k u v : S} (ea : k*u = raw w p) (eb : k*v = raw w q) (cp : IsRelPrime u v) :
    k.natDegree = 1 ∧ u.natDegree = 1 ∧ v.natDegree = 1 := by
  obtain ⟨p₀,p₂,q₀,q₂⟩ := pos_outer a hg
  obtain ⟨mid,other,outer,_⟩ := projected a hg
  have e (i : ℕ) : eval 1 (reflect (w-1) (rowPoly w q i)) = pop w q i := by
    rw [reflect_one_eval _ (rowPoly_degree a.boxB _),rowPoly_pop]
  have df : (raw w p).natDegree = 2 := tri_deg (by rwa [rowPoly_pop])
  have dg : (raw w q).natDegree = 2 := tri_deg (by rwa [rowPoly_pop])
  have dh : (flipped w q).natDegree = 2 := tri_deg (by rwa [e])
  have nz : k*u ≠ 0 := fun h => by rw [← ea,h,natDegree_zero] at df; omega
  have nz' : k*v ≠ 0 := fun h => by rw [← eb,h,natDegree_zero] at dg; omega
  have h := ordinary_corr a
  rw [← ea,← eb,mul_assoc,mul_assoc] at h
  have he := mul_left_cancel₀ (left_ne_zero_of_mul nz) h
  obtain ⟨z,hz⟩ := cp.dvd_of_dvd_mul_left (show u ∣ v * flipped w q by rw [← he]; exact dvd_mul_right _ _)
  have zn : u*z ≠ 0 := fun h => by rw [hz,h,natDegree_zero] at dh; omega
  rw [← ea,natDegree_mul (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz)] at df
  rw [← eb,natDegree_mul (left_ne_zero_of_mul nz') (right_ne_zero_of_mul nz')] at dg
  rw [hz,natDegree_mul (left_ne_zero_of_mul zn) (right_ne_zero_of_mul zn)] at dh
  have ne : middle (raw w p) ≠ middle (raw w q) := by
    simp only [middle,raw,tri_one,rowPoly_pop]
    have := pop_missing a hg 1
    omega
  have pos : 0 < total (raw w p) := by
    have := a.positive
    simp only [total,raw,tri_zero,tri_one,tri_two,rowPoly_pop]
    omega
  have same : total (raw w p) = total (raw w q) := by
    simp only [total,raw,tri_zero,tri_one,tri_two,rowPoly_pop]
    omega
  have unu : u.natDegree ≠ 0 := fun h => unequal_middle ea eb h (by omega) same pos ne
  have unk : k.natDegree ≠ 0 := by
    intro hk
    have tn : total (raw w q) = total (flipped w q) := by
      simp only [total,raw,flipped,tri_zero,tri_one,tri_two,rowPoly_pop,e]
      omega
    have mn : middle (raw w q) = middle (flipped w q) := by
      simp only [middle,raw,flipped,tri_one,rowPoly_pop,e]
    exact unequal_middle ((mul_comm u k).trans ea) hz.symm hk (by omega)
      (same.trans tn) pos (mn ▸ ne)
  omega

/-- In a nontrivial three-row pair one common and one residual factor
are linear in the row variable. -/
theorem split_linear (a : Admissible w g p q) (hg : 0 < g) :
    ∃ u v b c d e : R, lin u v * lin b c = raw w p ∧ lin u v * lin d e = raw w q ∧
      IsRelPrime (lin b c) (lin d e) := by
  have nz : raw w p ≠ 0 := by
    intro h
    have df : (raw w p).natDegree = 2 := tri_deg (by
      rw [rowPoly_pop]; exact (pos_outer a hg).2.1)
    rw [h,natDegree_zero] at df
    omega
  obtain ⟨b,c,k,cp,ea,eb⟩ := UniqueFactorizationMonoid.exists_reduced_factors _ nz (raw w q)
  obtain ⟨dk,db,dc⟩ := split_deg a hg ea eb cp
  refine ⟨k.coeff 0,k.coeff 1,b.coeff 0,b.coeff 1,c.coeff 0,c.coeff 1,?_⟩
  rw [← as_lin k dk,← as_lin b db,← as_lin c dc]
  exact ⟨ea,eb,cp⟩

end Diffraction.Family.Three
