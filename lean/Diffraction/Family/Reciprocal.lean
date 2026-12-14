import Diffraction.Family.Factors

/-! In the ordinary polynomial ring the two residual factors are reciprocal
in their own box. This also fixes their relative shift and sign. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Family.Three
open General Finset Polynomial
variable {w g : ℕ} {p q : XY}

def span (u v : R) := max u.natDegree v.natDegree

private theorem product_span {u v a b : R} (hu : u ≠ 0) (hv : v ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    max (u*a).natDegree (max (u*b+v*a).natDegree (v*b).natDegree) = span u v + span a b := by
  have h₁ := natDegree_mul hu ha
  have h₂ := natDegree_mul hu hb
  have h₃ := natDegree_mul hv ha
  have h₄ := natDegree_mul hv hb
  have le := natDegree_add_le (u*b) (v*a)
  unfold span
  rcases lt_trichotomy (u*b).natDegree (v*a).natDegree with h | h | h
  · have := natDegree_add_eq_right_of_natDegree_lt h
    omega
  · omega
  · have := natDegree_add_eq_left_of_natDegree_lt h
    omega

theorem row_factors {u v a b : R} (h : lin u v * lin a b = raw w p) :
    rowPoly w p 0 = u*a ∧ rowPoly w p 1 = u*b+v*a ∧ rowPoly w p 2 = v*b := by
  rw [lin_mul,raw] at h
  exact ⟨by simpa only [tri_zero] using congrArg (fun z : S => z.coeff 0) h.symm,
    by simpa only [tri_one] using congrArg (fun z : S => z.coeff 1) h.symm,
    by simpa only [tri_two] using congrArg (fun z : S => z.coeff 2) h.symm⟩

private theorem dimensions (hp : InBox w 3 p)
    (hh : atXY p ((w-1:ℕ):ℤ) 1 = 1) (ht : 0 < pop w p 0) (hb : 0 < pop w p 2)
    {u v a b : R} (h : lin u v * lin a b = raw w p) :
    u ≠ 0 ∧ v ≠ 0 ∧ a ≠ 0 ∧ b ≠ 0 ∧ span u v + span a b = w-1 := by
  obtain ⟨t,m,z⟩ := row_factors h
  have T : u*a ≠ 0 := by
    rw [← t]
    intro e
    rw [← rowPoly_pop,e,eval_zero] at ht
    omega
  have Z : v*b ≠ 0 := by
    rw [← z]
    intro e
    rw [← rowPoly_pop,e,eval_zero] at hb
    omega
  obtain ⟨hu,ha⟩ := mul_ne_zero_iff.mp T
  obtain ⟨hv,hb⟩ := mul_ne_zero_iff.mp Z
  have mid : (rowPoly w p 1).natDegree = w-1 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero (rowPoly_degree hp 1)
    rw [rowPoly_coeff hp,Nat.cast_one,hh]
    exact one_ne_zero
  refine ⟨hu,hv,ha,hb,?_⟩
  rw [← product_span hu hv ha hb,← t,← m,← z,mid]
  have := rowPoly_degree hp 0
  have := rowPoly_degree hp 2
  omega

def reverseLin (n : ℕ) (u v : R) := lin (reflect n v) (reflect n u)

private theorem product_flipped {u v b c : R} (h : lin u v * lin b c = raw w p)
    (hw : span u v + span b c = w-1) :
    flipped w p = reverseLin (span u v) u v * reverseLin (span b c) b c := by
  obtain ⟨h₀,h₁,h₂⟩ := row_factors h
  have du : u.natDegree ≤ span u v := le_max_left _ _
  have dv : v.natDegree ≤ span u v := le_max_right _ _
  have db : b.natDegree ≤ span b c := le_max_left _ _
  have dc : c.natDegree ≤ span b c := le_max_right _ _
  rw [flipped,h₀,h₁,h₂,← hw,reflect_add,reflect_mul _ _ dv dc,reflect_mul _ _ du db,
    reflect_mul _ _ du dc,reflect_mul _ _ dv db,reverseLin,reverseLin,lin_mul,add_comm
      (reflect (span u v) u * reflect (span b c) c)]

private theorem lin_degree (u : R) {v : R} (hv : v ≠ 0) : (lin u v).natDegree = 1 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    simp [lin,coeff_C,coeff_X,show n ≠ 0 by omega,show 1 ≠ n by omega]
  · simpa [lin] using hv

private theorem lin_ne (u : R) {v : R} (hv : v ≠ 0) : lin u v ≠ 0 := by
  have d := lin_degree u hv
  intro e
  rw [e,natDegree_zero] at d
  omega

private def countAtOne : S →+* ℤ := (evalRingHom 1).comp (evalRingHom 1)

private theorem count_raw (w : ℕ) (p : XY) :
    countAtOne (raw w p) = pop w p 0 + pop w p 1 + pop w p 2 := by
  simp [countAtOne,raw,tri,rowPoly_pop]

private theorem count_reverse (u v : R) :
    countAtOne (reverseLin (span u v) u v) = countAtOne (lin u v) := by
  have du : u.natDegree ≤ span u v := le_max_left _ _
  have dv : v.natDegree ≤ span u v := le_max_right _ _
  simp [countAtOne,reverseLin,lin,reflect_one_eval _ du,reflect_one_eval _ dv,add_comm]

private theorem factor_eq {b c d e : R}
    (hb : b ≠ 0) (hd : d ≠ 0) (he : e ≠ 0)
    (width : span b c = span d e) (cp : IsRelPrime (lin b c) (lin d e))
    (pos : countAtOne (lin d e) ≠ 0) (count : countAtOne (lin b c) = countAtOne (lin d e))
    (eq : lin b c * reverseLin (span b c) b c = lin d e * reverseLin (span d e) d e) :
    reverseLin (span b c) b c = lin d e := by
  obtain ⟨f,hf⟩ := cp.symm.dvd_of_dvd_mul_left
    (show lin d e ∣ lin b c * reverseLin (span b c) b c by rw [eq]; exact dvd_mul_right _ _)
  have hrev : reflect (span b c) b ≠ 0 := mt reflect_eq_zero_iff.mp hb
  have nz : f ≠ 0 := by
    intro z
    rw [z,mul_zero] at hf
    exact lin_ne _ hrev hf
  have df : f.natDegree = 0 := by
    have h := congrArg Polynomial.natDegree hf
    rw [reverseLin,lin_degree _ hrev,natDegree_mul (lin_ne _ he) nz,lin_degree _ he] at h
    omega
  rw [eq_C_of_natDegree_eq_zero df] at hf
  let m := f.coeff 0
  have hm : m ≠ 0 := by
    intro h
    rw [eq_C_of_natDegree_eq_zero df,show f.coeff 0 = 0 from h,map_zero] at nz
    contradiction
  have dm : m.natDegree = 0 := by
    have x := congrArg (fun z : S => z.coeff 0) hf
    have y := congrArg (fun z : S => z.coeff 1) hf
    change reverseLin (span b c) b c = lin d e * C m at hf
    have xb : (reflect (span b c) c).natDegree ≤ span b c :=
      natDegree_reflect_le.trans (max_le (le_refl _) (le_max_right _ _))
    have yb : (reflect (span b c) b).natDegree ≤ span b c :=
      natDegree_reflect_le.trans (max_le (le_refl _) (le_max_left _ _))
    have x' : reflect (span b c) c = d*m := by
      simpa [reverseLin,lin,coeff_mul_C,m] using x
    have y' : reflect (span b c) b = e*m := by
      simpa [reverseLin,lin,coeff_mul_C,m] using y
    rw [x',natDegree_mul hd hm,width] at xb
    rw [y',natDegree_mul he hm,width] at yb
    unfold span at xb yb
    omega
  have one : countAtOne (C m) = 1 := by
    apply mul_left_cancel₀ pos
    rw [mul_one,← map_mul,← hf,count_reverse,count]
  have me : m = 1 := by
    rw [eq_C_of_natDegree_eq_zero dm] at one ⊢
    simp [countAtOne] at one
    rw [one,map_one]
  change reverseLin (span b c) b c = lin d e * C m at hf
  rwa [me,map_one,mul_one] at hf

/-- The contact and count assumptions imply an exact factorization
with no remaining monomial ambiguity. -/
theorem factored (a : Admissible w g p q) (hg : 0 < g) :
    ∃ u v b c : R, span u v + span b c = w-1 ∧
      lin u v * lin b c = raw w p ∧ lin u v * reverseLin (span b c) b c = raw w q := by
  obtain ⟨u,v,b,c,d,e,hp,hq,cp⟩ := split_linear a hg
  obtain ⟨p₀,p₂,q₀,q₂⟩ := pos_outer a hg
  obtain ⟨mid,other,outer,_⟩ := projected a hg
  have h₁ : atXY p ((w-1:ℕ):ℤ) 1 = 1 := by
    simpa using (pop_full a.binaryA w 1).mp mid (w-1) (Nat.sub_lt a.positive (by decide))
  have h₂ : atXY q ((w-1:ℕ):ℤ) 1 = 1 := by
    have := a.positive
    rw [← a.ends _ _ (by omega),h₁]
  obtain ⟨hu,hv,hb,_,wp⟩ := dimensions a.boxA h₁ p₀ p₂ hp
  obtain ⟨_,_,hd,he,wq⟩ := dimensions a.boxB h₂ q₀ q₂ hq
  have nonzero : countAtOne (lin u v) * countAtOne (lin d e) ≠ 0 := by
    rw [← map_mul,hq,count_raw]
    have := pop_nonneg a.binaryB w 1
    omega
  have count : countAtOne (lin b c) = countAtOne (lin d e) := by
    apply mul_left_cancel₀ (left_ne_zero_of_mul nonzero)
    rw [← map_mul,← map_mul,hp,hq,count_raw,count_raw]
    omega
  refine ⟨u,v,b,c,wp,hp,?_⟩
  have eq : lin b c * reverseLin (span b c) b c = lin d e * reverseLin (span d e) d e := by
    have nz : lin u v * reverseLin (span u v) u v ≠ 0 :=
      mul_ne_zero (lin_ne _ hv) (lin_ne _ (mt reflect_eq_zero_iff.mp hu))
    apply mul_left_cancel₀ nz
    rw [mul_mul_mul_comm (lin u v),mul_mul_mul_comm (lin u v) _ (lin d e),
      hp,hq,← product_flipped hp wp,← product_flipped hq wq]
    exact ordinary_corr a
  rw [factor_eq hb hd he (by omega) cp (right_ne_zero_of_mul nonzero) count eq,hq]

end Diffraction.Family.Three
