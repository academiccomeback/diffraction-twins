import Diffraction.Recovery.FEMFlux

/-!
# Rigorous primal and reciprocal enclosures

The determinant formula is applied to every competitor in the
variational definition. No assumption about a numerical solver enters
the inequalities.
-/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Continuum
open MeasureTheory Finset

variable {w h i j : ℕ} {p : Nodes} {u : Potential} {σ : Conductivity}

def reciprocal (σ : Conductivity) : Conductivity := fun i j => 1 / σ i j

private theorem point_square {s : ℝ} (hs : 0 < s) (k x y X Y : ℝ) :
    2*k * (x*Y-y*X) ≤ s * (x^2+y^2) + k^2 * (1/s) * (X^2+Y^2) := by
  field_simp
  nlinarith only [sq_nonneg (s*x-k*Y),sq_nonneg (s*y+k*X)]

private theorem integrated_square (p : Nodes) (hu : Admissible w h u)
    (hi : i < w) (hj : j < h) {s : ℝ} (hs : 0 < s) (k : ℝ) :
    2*k * (∫ z, detDensity u p i j z ∂cell) ≤
      s * cellEnergy u i j + k^2 * (1/s) * cellEnergy (triangle p) i j := by
  obtain ⟨_,hx,hy⟩ := hu.square i hi j hj
  obtain ⟨_,hX,hY⟩ := triangle_square p i j
  have hu' := (hx.2.add hy.2).const_mul s
  have hp' := (hX.2.add hY.2).const_mul (k^2*(1/s))
  have hd := (det_fubini p hu hi hj).1.const_mul (2*k)
  unfold cellEnergy
  simp_rw [← integral_const_mul]
  simp only [Pi.add_apply] at hu' hp'
  rw [← integral_add hu' hp']
  apply integral_mono hd (hu'.add hp')
  intro z
  exact point_square hs k _ _ _ _

theorem energy_square (hw : 0 < w) (hh : 0 < h) (hσ : ∀ i j, 0 < σ i j)
    (hp : BottomTop w h p) (hu : Admissible w h u) (k : ℝ) :
    2*k ≤ energy w h σ u + k^2 * energy w h (reciprocal σ) (triangle p) := by
  calc
    _ = 2*k * ∑ j ∈ range h, ∑ i ∈ range w, (∫ z, detDensity u p i j z ∂cell) := by
      rw [determinant_one hw hh hp hu,mul_one]
    _ ≤ _ := by
      simp only [energy, reciprocal, mul_sum, ← sum_add_distrib, ← mul_assoc]
      refine sum_le_sum fun j hj => sum_le_sum fun i hi => ?_
      exact integrated_square p hu (mem_range.mp hi) (mem_range.mp hj) (hσ i j) k

theorem dual_positive (hw : 0 < w) (hh : 0 < h) (hσ : ∀ i j, 0 < σ i j)
    (hp : BottomTop w h p) :
    0 < energy w h (reciprocal σ) (triangle p) := by
  let v := trial (fun _ => 1/(w:ℝ))
  have hv : Admissible w h v := trial_admissible hw (uniform_slope hw)
  have he := energy_square hw hh hσ hp hv (energy w h σ v + 1)
  by_contra! hneg
  have hzero := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (energy w h σ v+1)) hneg
  have hnonneg := energy_nonneg w h (σ := σ) (fun i j => (hσ i j).le) v
  linarith

/-- Lower-bound the infimum, without requiring an attained minimum. -/
theorem trial_lower (hw : 0 < w) (hh : 0 < h) (hσ : ∀ i j, 0 < σ i j)
    (hp : BottomTop w h p) :
    1 / energy w h (reciprocal σ) (triangle p) ≤ conductance w h σ := by
  have hd := dual_positive hw hh hσ hp
  apply le_conductance hw
  intro v hv
  let D := energy w h (reciprocal σ) (triangle p)
  have he := energy_square hw hh hσ hp hv (1/D)
  have hc : (1/D)^2 * D = 1/D := by
    have : D ≠ 0 := hd.ne'
    field_simp
  change 2 * (1/D) ≤ energy w h σ v + (1/D)^2 * D at he
  change 1/D ≤ energy w h σ v
  rw [hc] at he
  linarith

def primal (w h : ℕ) (σ : Conductivity) (p : Nodes) : ℝ := energy w h σ (triangle p)
def dual (w h : ℕ) (σ : Conductivity) (p : Nodes) : ℝ := primal w h (reciprocal σ) p

theorem enclosure {σA σB : Conductivity} {a a' b b' : Nodes}
    (hw : 0 < w) (hh : 0 < h)
    (hA : ∀ i j, 0 < σA i j) (hB : ∀ i j, 0 < σB i j)
    (ha : LeftRight w h a) (ha' : BottomTop w h a')
    (hb : LeftRight w h b) (hb' : BottomTop w h b') :
    1 / (dual w h σA a' * primal w h σB b) ≤ conductance w h σA / conductance w h σB ∧
    conductance w h σA / conductance w h σB ≤ primal w h σA a * dual w h σB b' := by
  have hloA : 1/dual w h σA a' ≤ conductance w h σA := trial_lower hw hh hA ha'
  have hloB : 1/dual w h σB b' ≤ conductance w h σB := trial_lower hw hh hB hb'
  have hhiA : conductance w h σA ≤ primal w h σA a :=
    trial_upper hw ha (fun i j => (hA i j).le)
  have hhiB : conductance w h σB ≤ primal w h σB b :=
    trial_upper hw hb (fun i j => (hB i j).le)
  have hdA : 0 < dual w h σA a' := dual_positive hw hh hA ha'
  have hdB : 0 < dual w h σB b' := dual_positive hw hh hB hb'
  have hgA := lt_of_lt_of_le (one_div_pos.mpr hdA) hloA
  have hgB := lt_of_lt_of_le (one_div_pos.mpr hdB) hloB
  constructor
  · rw [show 1 / (dual w h σA a' * primal w h σB b) =
        1 / dual w h σA a' / primal w h σB b by ring]
    exact le_trans (div_le_div_of_nonneg_left (one_div_pos.mpr hdA).le hgB hhiB)
      (div_le_div_of_nonneg_right hloA hgB.le)
  · calc
      _ ≤ primal w h σA a / conductance w h σB :=
        div_le_div_of_nonneg_right hhiA hgB.le
      _ ≤ primal w h σA a / (1/dual w h σB b') :=
        div_le_div_of_nonneg_left (hgA.le.trans hhiA) (one_div_pos.mpr hdB) hloB
      _ = _ := by rw [div_div_eq_mul_div, div_one]

end Diffraction.Continuum
