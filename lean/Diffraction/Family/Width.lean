import Diffraction.Family.ColumnCounts

/-! Theorem 5. The minimum is taken over all matched, homometric binary
masks of height three satisfying the row and empty-column requirements. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Family
open General Finset Three

private theorem B_zero (g x j : ℕ) :
    atXY (B 1 g) x j = 0 ↔ ¬ Repeater.dead 1 g x j := by
  rw [B_at]
  simp [flag]

theorem empty_B (g : ℕ) :
    emptyColumns (7*g+5) (B 1 g) = (range g).image (fun i => 7*i+5) := by
  ext x
  have z₀ : atXY (B 1 g) x 0 = 0 ↔ ¬ Repeater.dead 1 g x 0 := by simpa using B_zero g x 0
  have z₁ : atXY (B 1 g) x 1 = 0 ↔ ¬ Repeater.dead 1 g x 1 := by simpa using B_zero g x 1
  have z₂ : atXY (B 1 g) x 2 = 0 ↔ ¬ Repeater.dead 1 g x 2 := by simpa using B_zero g x 2
  simp only [emptyColumns,mem_filter,mem_range,z₀,z₁,z₂,mem_image,Repeater.dead]
  constructor
  · intro h
    exact ⟨x/7,by omega,by omega⟩
  · rintro ⟨i,hi,rfl⟩
    omega

theorem width_example (g : ℕ) : Admissible (7*g+5) g (A 1 g) (B 1 g) := by
  refine ⟨by omega,box_A 1 g,box_B 1 g,binary_A _ _,binary_B _ _,?_,
    homometry _ _,?_,?_⟩
  · intro x y hx
    exact contacts 1 g x y (by omega)
  · refine ⟨1,by decide,?_⟩
    intro x hx
    change occupied (A 1 g) x 1
    rw [board_A]
    exact .inr (.inl ⟨by decide,by decide,hx⟩)
  · rw [empty_B,card_image_of_injective _ (by intro i j he; dsimp only at he; omega),card_range]

def widths (g : ℕ) : Set ℕ := { w | ∃ p q, Admissible w g p q }

def W (g : ℕ) : ℕ := sInf (widths g)

theorem width_example_mem (g : ℕ) : 7*g+5 ∈ widths g := ⟨_,_,width_example g⟩

theorem width_attained (g : ℕ) : W g ∈ widths g := Nat.sInf_mem ⟨_,width_example_mem g⟩

theorem width_min {w g : ℕ} {p q : XY} (a : Admissible w g p q) : W g ≤ w :=
  Nat.sInf_le (show w ∈ widths g from ⟨p,q,a⟩)

theorem width_bound {w g : ℕ} {p q : XY} (a : Admissible w g p q) (hg : 0 < g) :
    4*(g:ℝ)+2+Real.sqrt (8*(g:ℝ)*(g+1)) ≤ w := by
  obtain ⟨pos,sq⟩ := width_squared a hg
  rw [← le_sub_iff_add_le',Real.sqrt_le_iff,← sub_sub]
  exact ⟨by exact_mod_cast pos,by exact_mod_cast sq⟩

theorem theorem5 (g : ℕ) (hg : 0 < g) :
    4*(g:ℝ)+2+Real.sqrt (8*(g:ℝ)*(g+1)) ≤ W g ∧ W g ≤ 7*g+5 := by
  obtain ⟨p,q,h⟩ := width_attained g
  exact ⟨width_bound h hg,width_min (width_example g)⟩

theorem width_constant : (7:ℝ)/(4+Real.sqrt 8)-1 < 252/10000 := by
  have lo : (28284:ℝ)/10000 ≤ Real.sqrt 8 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  rw [sub_lt_iff_lt_add,div_lt_iff₀ (by positivity)]
  linarith

/-- An explicit threshold suffices for the asymptotic percentage claim. -/
theorem within_percent (g : ℕ) (hg : 10000 ≤ g) :
    (7*(g:ℝ)+5)/W g-1 < 252/10000 := by
  have min := (theorem5 g (by omega)).1
  have hg' : (10000:ℝ) ≤ g := by exact_mod_cast hg
  have lo : 28284*(g:ℝ)/10000 ≤ Real.sqrt (8*(g:ℝ)*(g+1)) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    nlinarith [sq_nonneg (g:ℝ)]
  have pos : 0 < (W g:ℝ) := by linarith
  rw [sub_lt_iff_lt_add,div_lt_iff₀ pos]
  linarith

end Diffraction.Family
