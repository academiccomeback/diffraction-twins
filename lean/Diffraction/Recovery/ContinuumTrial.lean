import Diffraction.Recovery.Continuum

/-!
# Variational upper and lower bounds

A trial takes a constant horizontal slope in each column, adding no
vertical gradient. The proof verifies all interface and endpoint traces.
-/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Continuum
open MeasureTheory Finset

variable {w h : ℕ} {σ : Conductivity} {d : ℕ → ℝ}

def trial (d : ℕ → ℝ) : Potential where
  value i _ z := (∑ a ∈ range i, d a) + d i * z.1
  dx i _ _ := d i
  dy _ _ _ := 0

private theorem square_continuous {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    SquareIntegrable f := by
  have hk := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  rw [SquareIntegrable, cell, edge, Measure.prod_restrict, ← Measure.volume_eq_prod]
  exact ⟨hf.continuousOn.integrableOn_compact hk,
    (hf.pow 2).continuousOn.integrableOn_compact hk⟩

theorem trial_admissible (hw : 0 < w) (hd : ∑ i ∈ range w, d i = 1) :
    Admissible w h (trial d) := by
  constructor
  · intro i _ j _
    refine ⟨square_continuous ?_, square_continuous continuous_const,
      square_continuous continuous_const⟩
    exact continuous_const.add (continuous_const.mul continuous_fst)
  · intro j _
    apply Filter.Eventually.of_forall
    intro b
    constructor
    · intro i _
      refine ⟨integrable_const _, ?_⟩
      intro t ht
      simp only [trial, mul_zero, add_zero, setIntegral_const, Measure.real, Real.volume_Icc,
        sub_zero, ENNReal.toReal_ofReal ht.1, smul_eq_mul, mul_comm]
    · intro i _
      simp [trial, sum_range_succ]
    · simp [trial]
    · rw [show w = (w-1)+1 by omega, sum_range_succ] at hd
      simpa only [trial, mul_one] using hd
  · intro i _
    apply Filter.Eventually.of_forall
    intro a
    constructor
    · intro j _
      exact ⟨integrable_const _, fun t _ => by simp [trial]⟩
    · intro j _
      rfl

@[simp] theorem cellEnergy_trial (d : ℕ → ℝ) (i j : ℕ) :
    cellEnergy (trial d) i j = d i ^ 2 := by
  simp [cellEnergy, trial]

theorem uniform_slope (hw : 0 < w) : ∑ _ ∈ range w, 1/(w:ℝ) = 1 := by
  have hw' : (w:ℝ) ≠ 0 := by exact_mod_cast hw.ne'
  rw [sum_const, card_range, nsmul_eq_mul, mul_one_div, div_self hw']

theorem energy_nonneg (w h : ℕ) (hσ : ∀ i j, 0 ≤ σ i j) (u : Potential) :
    0 ≤ energy w h σ u :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (hσ _ _) (cellEnergy_nonneg _ _ _)

theorem conductance_le {u : Potential} (hσ : ∀ i j, 0 ≤ σ i j) (hu : Admissible w h u) :
    conductance w h σ ≤ energy w h σ u := by
  rw [conductance]
  refine csInf_le ?_ ⟨u,hu,rfl⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨v,_,rfl⟩
  exact energy_nonneg w h hσ v

theorem le_conductance {L : ℝ} (hw : 0 < w)
    (hL : ∀ u, Admissible w h u → L ≤ energy w h σ u) :
    L ≤ conductance w h σ := by
  apply le_csInf
  · exact ⟨_, _, trial_admissible hw (uniform_slope hw), rfl⟩
  rintro _ ⟨u,hu,rfl⟩
  exact hL u hu

/-- A row whose material conductivity is bounded below by `c j`
has energy at least `c j / w`. -/
theorem conductance_lower (hw : 0 < w) {c : ℕ → ℝ}
    (hc : ∀ j, 0 ≤ c j) (hmin : ∀ j < h, ∀ i < w, c j ≤ σ i j) :
    (∑ j ∈ range h, c j) / w ≤ conductance w h σ := by
  apply le_conductance hw
  intro u hu
  rw [sum_div]
  refine sum_le_sum fun j hj => ?_
  rw [← mul_one_div]
  apply le_trans (mul_le_mul_of_nonneg_left (hu.row_lower hw (mem_range.mp hj)) (hc j))
  rw [mul_sum]
  exact sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_right (hmin j (mem_range.mp hj) i (mem_range.mp hi))
      (cellEnergy_nonneg u i j)

/-- A piecewise linear trial with specified slopes and per-row cost bound. -/
theorem conductance_upper (hw : 0 < w) (hσ : ∀ i j, 0 ≤ σ i j)
    (hd : ∑ i ∈ range w, d i = 1) {R : ℝ}
    (hcost : ∀ j < h, (∑ i ∈ range w, σ i j * d i ^ 2) ≤ R) :
    conductance w h σ ≤ h * R := by
  apply le_trans (conductance_le hσ (trial_admissible hw hd))
  simp only [energy, cellEnergy_trial]
  rw [show (h:ℝ) * R = ∑ _ ∈ range h, R by rw [sum_const,card_range,nsmul_eq_mul]]
  exact sum_le_sum fun j hj => hcost j (mem_range.mp hj)

/-- Comparison to homogeneous sheets for any positive bounded conductivity. -/
theorem sheet_bounds (hw : 0 < w) {ε : ℝ} (hε : 0 < ε)
    (hmin : ∀ i j, ε ≤ σ i j) (hmax : ∀ i j, σ i j ≤ 1) :
    ε * h / w ≤ conductance w h σ ∧ conductance w h σ ≤ (h : ℝ) / w := by
  constructor
  · have he := conductance_lower (h := h) hw (c := fun _ => ε) (fun _ => hε.le)
      (fun j _ i _ => hmin i j)
    simpa only [sum_const, card_range, nsmul_eq_mul, mul_comm ε] using he
  rw [← mul_one_div]
  apply conductance_upper hw (fun i j => hε.le.trans (hmin i j)) (uniform_slope hw)
  intro j _
  calc
    _ ≤ ∑ _ ∈ range w, 1 * (1/(w:ℝ))^2 :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hmax i j) (sq_nonneg _)
    _ = 1 / (w:ℝ) := by
      have hw' : (w:ℝ) ≠ 0 := by exact_mod_cast hw.ne'
      rw [sum_const, card_range, nsmul_eq_mul]
      field_simp

end Diffraction.Continuum
