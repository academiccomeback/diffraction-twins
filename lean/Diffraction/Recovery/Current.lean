import Diffraction.Recovery.Minimum

set_option autoImplicit false
noncomputable section
namespace Diffraction.Continuum
open MeasureTheory Finset

variable {w h i j : ℕ} {σ : Conductivity} {u v : Potential}

/-! A voltage test has unit drop across the electrodes. The weak
electrode current is the integral of the current density against its
gradient. Stationarity makes the choice of test immaterial. Positive
current is directed from the unit-potential electrode to the zero one. -/

def Stationary (w h : ℕ) (σ : Conductivity) (u : Potential) : Prop :=
  ∀ v, Admissible w h v → gradientPair w h σ u v = energy w h σ u

private theorem zero_linear_term {D B : ℝ} (hd : 0 ≤ D)
    (test : ∀ t : ℝ, 0 ≤ t^2 * D + 2*t*B) : B = 0 := by
  have pos : 0 < D+1 := by linarith
  have bound := mul_nonneg (test (-B/(D+1))) (sq_nonneg (D+1))
  have eq : ((-B/(D+1))^2 * D + 2*(-B/(D+1))*B) * (D+1)^2 = -(D+2)*B^2 := by
    field_simp
    ring
  rw [eq] at bound
  by_contra h
  exact (not_lt_of_ge bound) (mul_neg_of_neg_of_pos (by linarith) (sq_pos_of_ne_zero h))

theorem minimum_stationary (hσ : ∀ i j, 0 ≤ σ i j) (hu : Admissible w h u)
    (hmin : energy w h σ u = conductance w h σ) : Stationary w h σ u := by
  intro v hv
  apply sub_eq_zero.mp
  apply zero_linear_term (energy_nonneg w h hσ (combine 1 (-1) u v))
  intro t
  have ht := conductance_le hσ (hu.combine hv (show (1-t)+t=1 by ring))
  rw [← hmin, energy_combine _ hu hv] at ht
  rw [energy_combine _ hu hv]
  linarith only [ht]

theorem difference_energy (hu : Admissible w h u) (hs : Stationary w h σ u)
    (hv : Admissible w h v) :
    energy w h σ (combine 1 (-1) u v) = energy w h σ v - energy w h σ u := by
  rw [energy_combine _ hu hv, hs v hv]
  ring

theorem stationary_iff (hw : 0 < w) (hσ : ∀ i j, 0 ≤ σ i j) (hu : Admissible w h u) :
    Stationary w h σ u ↔ energy w h σ u = conductance w h σ := by
  refine ⟨fun hs => le_antisymm (le_conductance hw ?_) (conductance_le hσ hu),
    minimum_stationary hσ hu⟩
  intro v hv
  rw [← sub_nonneg, ← difference_energy hu hs hv]
  exact energy_nonneg _ _ hσ _

/-- The unit-voltage current computed with any voltage test is the
variational conductance. No pointwise derivative on an electrode is used. -/
theorem current_eq (hw : 0 < w) (hσ : ∀ i j, 0 ≤ σ i j)
    (hu : Admissible w h u) (hs : Stationary w h σ u) (hv : Admissible w h v) :
    gradientPair w h σ u v = conductance w h σ :=
  (hs v hv).trans ((stationary_iff hw hσ hu).mp hs)

def columnCurrent (h : ℕ) (σ : Conductivity) (u : Potential) (i : ℕ) : ℝ :=
  ∑ j ∈ range h, σ i j * ∫ z, u.dx i j z ∂cell

/-- With a unit-slope ramp across a chosen column, the current is
the integral of σ times the horizontal derivative over that column. -/
theorem column_current_eq (hσ : ∀ i j, 0 ≤ σ i j) (hu : Admissible w h u)
    (hs : Stationary w h σ u) (hi : i < w) :
    columnCurrent h σ u i = conductance w h σ := by
  let d := fun k : ℕ => if i = k then (1:ℝ) else 0
  have hd : ∑ k ∈ range w, d k = 1 := by simp [d,hi]
  have htest := current_eq (by omega : 0 < w) hσ hu hs (trial_admissible (by omega) hd)
  rw [← htest]
  apply sum_congr rfl
  intro j _
  rw [sum_eq_single_of_mem i (mem_range.mpr hi)]
  · simp [cellPair,trial,d]
  intro k _ hk
  simp [cellPair,trial,d,Ne.symm hk]


/-- The ambiguity at null sets is kept explicit, cell by cell. -/
def SameField (w h : ℕ) (u v : Potential) : Prop :=
  ∀ i < w, ∀ j < h, u.value i j =ᵐ[cell] v.value i j ∧
    u.dx i j =ᵐ[cell] v.dx i j ∧ u.dy i j =ᵐ[cell] v.dy i j

private theorem eq_of_sq {f g : ℝ × ℝ → ℝ}
    (hf : SquareIntegrable f) (hg : SquareIntegrable g)
    (hz : (∫ z, (f z - g z)^2 ∂cell) ≤ 0) : f =ᵐ[cell] g := by
  have hp : 0 ≤ fun z => (f z - g z)^2 := fun z => sq_nonneg _
  have e := (integral_eq_zero_iff_of_nonneg hp (hf.sub hg).2).mp
    (le_antisymm hz (integral_nonneg hp))
  filter_upwards [e] with z he
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp he)

theorem minimum_unique (hσ : ∀ i j, 0 < σ i j)
    (hu : Admissible w h u) (hv : Admissible w h v)
    (h₁ : energy w h σ u = conductance w h σ)
    (h₂ : energy w h σ v = conductance w h σ) : SameField w h u v := by
  have hs := minimum_stationary (fun i j => (hσ i j).le) hu h₁
  have diff := difference_energy hu hs hv
  rw [h₁,h₂,sub_self] at diff
  intro i hi j hj
  have joint (k : ℕ) (hk : k < w) :
      (∫ z, (u.dx k j z-v.dx k j z)^2 ∂cell) = 0 ∧
      (∫ z, (u.dy k j z-v.dy k j z)^2 ∂cell) = 0 := by
    have le := cell_le_energy (fun i j => (hσ i j).le) (combine 1 (-1) u v) hk hj
    rw [diff_cell hu hv hk hj,diff] at le
    have hn := nonpos_of_mul_nonpos_right le (hσ k j)
    have hp := integral_nonneg (μ := cell) (f := fun z => (u.dx k j z-v.dx k j z)^2) (fun _ => sq_nonneg _)
    have hq := integral_nonneg (μ := cell) (f := fun z => (u.dy k j z-v.dy k j z)^2) (fun _ => sq_nonneg _)
    constructor <;> linarith only [hn,hp,hq]
  obtain ⟨fu,xu,yu⟩ := hu.square i hi j hj
  obtain ⟨fv,xv,yv⟩ := hv.square i hi j hj
  refine ⟨eq_of_sq fu fv ?_,eq_of_sq xu xv (joint i hi).1.le,eq_of_sq yu yv (joint i hi).2.le⟩
  exact (value_control hu hv hi hj).trans (by
    rw [sum_eq_zero fun k hk => (joint k (mem_range.mp hk)).1,mul_zero])

end Diffraction.Continuum
