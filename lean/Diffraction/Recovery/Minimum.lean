import Diffraction.Recovery.ValueBound
import Diffraction.Recovery.PotentialLimit

/-!
# Rapid minimizing sequences

Take competitors within `(1/4)^n` of the energy infimum. The midpoint
is admissible, so the parallelogram identity bounds the squared gradient
distance between successive competitors by `4 * (1/4)^n`. This argument
does not assume any smoothness of the conductivity across interfaces.
-/

set_option autoImplicit false
noncomputable section
namespace Diffraction.Continuum
open MeasureTheory Finset Filter Topology

structure Minimizing (w h : ℕ) (σ : Conductivity) (U : ℕ → Potential) : Prop where
  admissible : ∀ n, Admissible w h (U n)
  cost : ∀ n, energy w h σ (U n) ≤ conductance w h σ + (1/4:ℝ)^n

variable {w h : ℕ} {σ : Conductivity} {U : ℕ → Potential} {u v : Potential}

theorem exists_minimizing (hw : 0 < w) (h : ℕ) (σ : Conductivity) :
    ∃ U : ℕ → Potential, Minimizing w h σ U := by
  have hseq (n : ℕ) : ∃ u, Admissible w h u ∧
      energy w h σ u ≤ conductance w h σ + (1/4:ℝ)^n := by
    have hn : Set.Nonempty {E | ∃ u, Admissible w h u ∧ energy w h σ u = E} :=
      ⟨_,_,trial_admissible hw (uniform_slope hw),rfl⟩
    obtain ⟨_,⟨u,hu,rfl⟩,he⟩ := exists_lt_of_csInf_lt hn
      (show conductance w h σ < conductance w h σ + (1/4:ℝ)^n from
        lt_add_of_pos_right _ (by positivity))
    exact ⟨u,hu,he.le⟩
  choose U hU hE using hseq
  exact ⟨U,hU,hE⟩

theorem Minimizing.limit (hu : Minimizing w h σ U) (hσ : ∀ i j, 0 ≤ σ i j) :
    Tendsto (fun n => energy w h σ (U n)) atTop (𝓝 (conductance w h σ)) := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/4 by norm_num)
    (show (1/4:ℝ)<1 by norm_num)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using ht.const_add (conductance w h σ))
    (fun n => conductance_le hσ (hu.admissible n)) hu.cost

theorem Minimizing.distance (hu : Minimizing w h σ U) (hσ : ∀ i j, 0 ≤ σ i j) (n : ℕ) :
    energy w h σ (combine 1 (-1) (U (n+1)) (U n)) ≤ 4 * (1/4:ℝ)^n := by
  have hmid := conductance_le hσ ((hu.admissible (n+1)).combine (hu.admissible n)
    (show (1/2:ℝ)+1/2=1 by norm_num))
  rw [energy_combine _ (hu.admissible (n+1)) (hu.admissible n)] at hmid ⊢
  have hn := hu.cost (n+1)
  rw [pow_succ] at hn
  linarith only [hmid, hn, hu.cost n, show (0:ℝ) ≤ (1/4:ℝ)^n by positivity]

theorem cell_le_energy (hσ : ∀ i j, 0 ≤ σ i j) (u : Potential)
    {i j : ℕ} (hi : i < w) (hj : j < h) : σ i j * cellEnergy u i j ≤ energy w h σ u := by
  have he (k l : ℕ) := mul_nonneg (hσ k l) (cellEnergy_nonneg u k l)
  exact le_trans (single_le_sum (f := fun k => σ k j * cellEnergy u k j)
    (fun k _ => he k j) (mem_range.mpr hi)) (single_le_sum
      (f := fun l => ∑ k ∈ range w, σ k l * cellEnergy u k l)
      (fun l _ => sum_nonneg (fun k _ => he k l)) (mem_range.mpr hj))

theorem diff_cell (hu : Admissible w h u) (hv : Admissible w h v)
    {i j : ℕ} (hi : i < w) (hj : j < h) :
    cellEnergy (combine 1 (-1) u v) i j =
      (∫ z, (u.dx i j z-v.dx i j z)^2 ∂cell) + (∫ z, (u.dy i j z-v.dy i j z)^2 ∂cell) := by
  obtain ⟨_,xu,yu⟩ := hu.square i hi j hj
  obtain ⟨_,xv,yv⟩ := hv.square i hi j hj
  simp only [cellEnergy,combine, one_mul,neg_one_mul,← sub_eq_add_neg]
  exact integral_add (xu.sub xv).2 (yu.sub yv).2

theorem Minimizing.gradients (hu : Minimizing w h σ U) (hσ : ∀ i j, 0 < σ i j)
    {i j : ℕ} (hi : i < w) (hj : j < h) (n : ℕ) :
    (∫ z, ((U (n+1)).dx i j z - (U n).dx i j z)^2 ∂cell) ≤ 4/σ i j*(1/4:ℝ)^n ∧
    (∫ z, ((U (n+1)).dy i j z - (U n).dy i j z)^2 ∂cell) ≤ 4/σ i j*(1/4:ℝ)^n := by
  have hσ' (a b : ℕ) := (hσ a b).le
  have he := (cell_le_energy hσ' _ hi hj).trans (hu.distance hσ' n)
  rw [diff_cell (hu.admissible (n+1)) (hu.admissible n) hi hj] at he
  rw [div_mul_eq_mul_div,le_div_iff₀ (hσ i j),le_div_iff₀ (hσ i j)]
  constructor
  · refine le_trans ?_ he
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)) (hσ' i j)
  · refine le_trans ?_ he
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)) (hσ' i j)

theorem Minimizing.approach (hu : Minimizing w h σ U) (hσ : ∀ i j, 0 < σ i j) :
    Approach w h U := by
  have sq (n i : ℕ) (hi : i < w) (j : ℕ) (hj : j < h) :=
    (hu.admissible n).square i hi j hj
  refine ⟨hu.admissible,?_,?_,?_⟩
  · intro i hi j hj
    refine ⟨fun n => (sq n i hi j hj).1,
      fun n => (sq (n+1) i hi j hj).1.sub (sq n i hi j hj).1,
      factor i * (∑ k ∈ range w, 4/σ k j), ?_⟩
    intro n
    refine le_trans (value_control (hu.admissible (n+1)) (hu.admissible n) hi hj) ?_
    rw [mul_assoc,sum_mul]
    exact mul_le_mul_of_nonneg_left
      (sum_le_sum fun k hk => (hu.gradients hσ (mem_range.mp hk) hj n).1) (factor_nonneg i)
  · intro i hi j hj
    exact ⟨fun n => (sq n i hi j hj).2.1,
      fun n => (sq (n+1) i hi j hj).2.1.sub (sq n i hi j hj).2.1, 4/σ i j,
      fun n => (hu.gradients hσ hi hj n).1⟩
  · intro i hi j hj
    exact ⟨fun n => (sq n i hi j hj).2.2,
      fun n => (sq (n+1) i hi j hj).2.2.sub (sq n i hi j hj).2.2, 4/σ i j,
      fun n => (hu.gradients hσ hi hj n).2⟩

/-- For every positive piecewise-constant material the continuum infimum
is an attained minimum in the stated linewise Sobolev class. -/
theorem exists_minimum (hw : 0 < w) (h : ℕ) (hσ : ∀ i j, 0 < σ i j) :
    ∃ u, Admissible w h u ∧ energy w h σ u = conductance w h σ := by
  obtain ⟨U,hU⟩ := exists_minimizing hw h σ
  have ha := hU.approach hσ
  exact ⟨_,ha.limit_admissible,tendsto_nhds_unique (ha.energy_limit σ)
    (hU.limit fun i j => (hσ i j).le)⟩

end Diffraction.Continuum

