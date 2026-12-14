import Diffraction.General.Edits

set_option autoImplicit false
noncomputable section
namespace Diffraction.General
open AddMonoidAlgebra Finset
open scoped Pointwise


/-! Bounds for the two linear edit terms before applying the vertical word.
The source bits may agree. -/
variable {k n : ℕ}

def mixed (d : Word n) (b c : Bool) (p q : XY) (E G : Changes) :=
  turn (strip b d) * delta p E - turn (strip c d) * delta q G

theorem one_column (d : Word n) (b : Bool) (p : XY) (E : Changes) (t : ℤ) :
    weight ((turn (strip b d) * delta p E).coeff t) ≤ E.card * 6 := by
  rw [delta, Finset.mul_sum, coeff_sum, Finsupp.finsetSum_apply]
  refine (weight_sum _ _).trans ?_
  rw [← smul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro a _
  simp only [dot, coeff_mul_single_apply, turn_coeff, weight_shift,
    editSign_abs, mul_one, weight_revY]
  exact strip_col _ _ _

theorem mixed_weight (d : Word n) (b c : Bool) (p q : XY) {E G : Changes}
    (he : E.card ≤ k) (hg : G.card ≤ k) (t : ℤ) :
    weight ((mixed d b c p q E G).coeff t) ≤ 12*k := by
  rw [mixed, coeff_sub, Finsupp.sub_apply]
  refine (weight_sub _ _).trans ?_
  have a := one_column d b p E t
  have z := one_column d c q G t
  omega

theorem one_bounds (hn : 2 ≤ n) (d : Word n) (b : Bool) (p : XY) {E : Changes}
    (he : inside (12*n) (9*n) E) {t j : ℤ}
    (h : atXY (turn (strip b d) * delta p E) t j ≠ 0) :
    -10*(n:ℤ) ≤ j ∧ j ≤ 10*(n:ℤ) := by
  rw [delta,Finset.mul_sum,atXY_sum] at h
  obtain ⟨a,ha,hnz⟩ := exists_ne_zero_of_sum_ne_zero h
  simp only [atXY,dot,coeff_mul_single_apply,turn_coeff,revY_coeff] at hnz
  have bounds := strip_bounds b d (x := -(t + -(a.1:ℤ))) (y := -(j + -(a.2:ℤ)))
    (left_ne_zero_of_mul hnz)
  have := (he a ha).2
  omega

theorem mixed_support (hn : 2 ≤ n) (d : Word n) (b c : Bool) (p q : XY) {E G : Changes}
    (he : inside (12*n) (9*n) E) (hg : inside (12*n) (9*n) G)
    (t : ℤ) (j : ℤ) (hj : j ∈ ((mixed d b c p q E G).coeff t).coeff.support) :
    -10*(n:ℤ) ≤ j ∧ j ≤ 10*(n:ℤ) := by
  have h : atXY (mixed d b c p q E G) t j ≠ 0 := Finsupp.mem_support_iff.mp hj
  rw [mixed,atXY_sub] at h
  by_cases z : atXY (turn (strip b d) * delta p E) t j = 0
  · exact one_bounds hn d c q hg (show atXY _ t j ≠ 0 from fun u => h (by rw [z,u,sub_zero]))
  exact one_bounds hn d b p he z

theorem mixed_vertical (hn : 2 ≤ n) (d s : Word n) (hs : VGood k s)
    (b c : Bool) (p q : XY) {E G : Changes}
    (he : E ∈ possible (12*n) (9*n) k) (hg : G ∈ possible (12*n) (9*n) k)
    (t : ℤ) (h : t ∈ Columns (mixed d b c p q E G)) :
    4*k < weight ((liftY (vertR s) * mixed d b c p q E G +
      liftY (vert s) * turn (mixed d b c p q E G)).coeff t) := by
  obtain ⟨ei,ec⟩ := possible_iff.mp he
  obtain ⟨gi,gc⟩ := possible_iff.mp hg
  have bound := mixed_support hn d b c p q ei gi
  have mass_bound := mixed_weight d b c p q ec gc
  simp only [coeff_add,Finsupp.add_apply,liftY_apply,coeff_single_mul_apply,neg_zero,zero_add,
    turn_coeff]
  refine hs _ _ (.inl (Finsupp.mem_support_iff.mp h)) ?_ (bound t) ?_
  · rw [weight_revY]
    have := mass_bound t
    have := mass_bound (-t)
    omega
  · intro j hj
    have := bound (-t) (-j) (by simpa [Finsupp.mem_support_iff] using hj)
    omega

end Diffraction.General
