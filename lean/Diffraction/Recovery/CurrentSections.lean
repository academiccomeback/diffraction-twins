import Diffraction.Recovery.Current
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

set_option autoImplicit false
noncomputable section
namespace Diffraction.Continuum
open MeasureTheory Finset

variable {w h i j : ℕ} {σ : Conductivity} {u v : Potential}

/-! In a rectangle of conductive squares, the total current crossing
almost every vertical cut is equal to the energy at unit voltage. No
smoothness or assumed convergence to a discrete solution is used. -/

def sectionCurrent (h : ℕ) (σ : Conductivity) (u : Potential) (i : ℕ) (a : ℝ) : ℝ :=
  ∑ j ∈ range h, σ i j * ∫ b, u.dx i j (a,b) ∂edge

theorem section_integrable (hu : Admissible w h u) (hi : i < w) :
    Integrable (sectionCurrent h σ u i) edge :=
  integrable_finsetSum _ fun j hj =>
    ((hu.square i hi j (mem_range.mp hj)).2.1.1.integral_prod_left).const_mul _

theorem section_mean (hu : Admissible w h u) (hi : i < w) :
    (∫ a, sectionCurrent h σ u i a ∂edge) = columnCurrent h σ u i := by
  unfold sectionCurrent columnCurrent
  rw [integral_finsetSum _ fun j hj =>
    ((hu.square i hi j (mem_range.mp hj)).2.1.1.integral_prod_left).const_mul _]
  apply sum_congr rfl
  intro j hj
  rw [integral_const_mul,integral_prod _ (hu.square i hi j (mem_range.mp hj)).2.1.1]

namespace SectionTest

variable {f : ℝ → ℝ}

def primitive (f : ℝ → ℝ) (a : ℝ) := ∫ t in (0:ℝ)..a, f t ∂edge

theorem primitive_cont (hf : Integrable f edge) : Continuous (primitive f) := by
  let : NullSingletonClass edge := by unfold edge; infer_instance
  exact hf.continuous_primitive 0

theorem primitive_eq {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) :
    primitive f a = ∫ t in Set.Icc 0 a, f t := by
  let : NullSingletonClass edge := by unfold edge; infer_instance
  rw [primitive,intervalIntegral.integral_of_le ha.1,← integral_Icc_eq_integral_Ioc,
    edge,Measure.restrict_restrict measurableSet_Icc,
    Set.inter_eq_self_of_subset_left (Set.Icc_subset_Icc_right ha.2)]

@[simp] theorem primitive_zero : primitive f 0 = 0 := by simp [primitive]

theorem primitive_one (h : ∫ t, f t ∂edge = 1) : primitive f 1 = 1 := by
  rw [primitive_eq (by simp : (1:ℝ) ∈ Set.Icc (0:ℝ) 1)]
  exact h

def test (i : ℕ) (f : ℝ → ℝ) : Potential where
  value k _ z := if k = i then primitive f z.1 else if k < i then 0 else 1
  dx k _ z := if k = i then f z.1 else 0
  dy _ _ _ := 0

theorem admissible (hi : i < w) (hf : Integrable f edge) (hf2 : Integrable (fun x => f x ^ 2) edge)
    (hone : ∫ t, f t ∂edge = 1) : Admissible w h (test i f) := by
  constructor
  · intro k _ j _
    refine ⟨square_continuous ?_,?_,square_continuous continuous_const⟩
    · by_cases he : k = i
      · simpa only [test,if_pos he] using
          (show Continuous (fun z : ℝ × ℝ => primitive f z.1) from (primitive_cont hf).comp continuous_fst)
      · simp only [test,if_neg he]
        exact continuous_const
    by_cases he : k = i
    · simp only [test, if_pos he]
      exact ⟨hf.comp_fst edge,hf2.comp_fst edge⟩
    · simp only [test, if_neg he]
      exact square_continuous continuous_const
  · intro j _
    refine Filter.Eventually.of_forall (fun b => ?_)
    constructor
    · intro k _
      by_cases he : k = i
      · refine ⟨by simpa only [test, if_pos he] using hf,?_⟩
        intro t ht
        simp only [test,if_pos he,primitive_zero,zero_add,primitive_eq ht]
      · refine ⟨by simp only [test, if_neg he]; exact integrable_const _,?_⟩
        intro t _
        simp [test,he]
    · intro k _
      simp only [test,primitive_one hone,primitive_zero]
      split_ifs <;> first | rfl | omega
    · simp only [test,primitive_zero]
      split_ifs <;> first | rfl | omega
    · simp only [test,primitive_one hone]
      split_ifs <;> first | rfl | omega
  · intro k _
    refine Filter.Eventually.of_forall (fun a => ?_)
    refine ⟨fun j _ => ⟨integrable_const _,fun t _ => ?_⟩, fun j _ => rfl⟩
    simp [test]

theorem weighted_mean (hσ : ∀ i j, 0 ≤ σ i j) (hu : Admissible w h u)
    (hs : Stationary w h σ u) (hi : i < w)
    (hf : Integrable f edge) (hf2 : Integrable (fun x => f x ^ 2) edge)
    (hone : ∫ t, f t ∂edge = 1) :
    (∫ a, sectionCurrent h σ u i a * f a ∂edge) = conductance w h σ := by
  have htest := current_eq (by omega : 0 < w) hσ hu hs (admissible hi hf hf2 hone)
  have hi2 : SquareIntegrable (fun z => f z.1) := ⟨hf.comp_fst edge,hf2.comp_fst edge⟩
  have hm (j : ℕ) (hj : j ∈ range h) :=
    (hu.square i hi j (mem_range.mp hj)).2.1.mul hi2
  have hi3 (j : ℕ) (hj : j ∈ range h) :
      Integrable (fun a => (σ i j * ∫ b, u.dx i j (a,b) ∂edge) * f a) edge := by
    have int := ((hm j hj).integral_prod_left).const_mul (σ i j)
    simpa only [integral_mul_const,mul_assoc] using int
  rw [← htest]
  unfold sectionCurrent gradientPair
  simp_rw [sum_mul]
  rw [integral_finsetSum _ hi3]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_eq_single_of_mem i (mem_range.mpr hi)]
  · simp only [cellPair,test,if_true,mul_zero,add_zero]
    rw [integral_prod _ (hm j hj)]
    simp_rw [integral_mul_const,mul_assoc]
    rw [integral_const_mul]
  intro k _ hk
  simp [cellPair,test,hk]

def offset (s : Set ℝ) : ℝ := 1 - edge.real s
def slope (s : Set ℝ) (x : ℝ) := s.indicator (fun _ => (1:ℝ)) x + offset s

theorem slope_facts {s : Set ℝ} (hs : MeasurableSet s) :
    Integrable (slope s) edge ∧ Integrable (fun x => slope s x ^ 2) edge ∧
    (∫ x, slope s x ∂edge) = 1 := by
  have hind := (integrable_const (μ := edge) (1:ℝ)).indicator hs
  have hoff := integrable_const (μ := edge) (offset s)
  refine ⟨hind.add hoff,?_,?_⟩
  · apply ((hind.const_mul (1+2*offset s)).add (integrable_const (offset s ^ 2))).congr
    filter_upwards with x
    by_cases hx : x ∈ s <;> simp [slope,hx]
    ring
  · unfold slope
    rw [integral_add hind hoff,integral_indicator_const _ hs,integral_const,
      probReal_univ,one_smul,smul_eq_mul,offset]
    ring

end SectionTest

open SectionTest in
/-- The weak current can also be measured by integrating the horizontal
component of the current density across almost every transverse section.
The sign convention is positive for current toward x = 0. -/
theorem section_current_eq (hσ : ∀ i j, 0 ≤ σ i j) (hu : Admissible w h u)
    (hs : Stationary w h σ u) (hi : i < w) :
    sectionCurrent h σ u i =ᵐ[edge] (fun _ => conductance w h σ) := by
  have hm := (section_mean (σ := σ) hu hi).trans (column_current_eq hσ hu hs hi)
  have hf := section_integrable (σ := σ) hu hi
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ _ => hf.integrableOn) (fun _ _ _ => (integrable_const _).integrableOn)
  intro s meas _
  obtain ⟨h1,h2,h3⟩ := slope_facts meas
  have hw := weighted_mean hσ hu hs hi h1 h2 h3
  have ident (x : ℝ) : sectionCurrent h σ u i x * slope s x =
      s.indicator (sectionCurrent h σ u i) x + sectionCurrent h σ u i x * offset s := by
    by_cases hx : x ∈ s <;> simp [slope,hx,mul_add]
  simp_rw [ident] at hw
  rw [integral_add (hf.indicator meas) (hf.mul_const _),
    integral_indicator meas,integral_mul_const,hm,offset] at hw
  rw [setIntegral_const,smul_eq_mul]
  linarith only [hw]

theorem physical_solution (hw : 0 < w) (h : ℕ) (hσ : ∀ i j, 0 < σ i j) :
    ∃ u, Admissible w h u ∧ Stationary w h σ u ∧
      (∀ i < w, sectionCurrent h σ u i =ᵐ[edge] (fun _ => conductance w h σ)) ∧
      (∀ v, Admissible w h v → Stationary w h σ v → SameField w h u v) := by
  obtain ⟨u,hu,hmin⟩ := exists_minimum hw h hσ
  have pos : ∀ i j, 0 ≤ σ i j := fun i j => (hσ i j).le
  have hs := minimum_stationary pos hu hmin
  exact ⟨u,hu,hs,fun i hi => section_current_eq pos hu hs hi,
    fun _ hv hstat => minimum_unique hσ hu hv hmin ((stationary_iff hw pos hv).mp hstat)⟩

/-- Multiply both the potential and its weak derivatives by the
applied voltage, keeping the grounded electrode fixed. -/
def drive (V : ℝ) (u : Potential) : Potential where
  value i j z := V * u.value i j z
  dx i j z := V * u.dx i j z
  dy i j z := V * u.dy i j z

theorem drive_energy (V : ℝ) : energy w h σ (drive V u) = V^2 * energy w h σ u := by
  simp only [energy, cellEnergy, drive, mul_pow, ← mul_add, integral_const_mul, mul_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  ring

theorem drive_minimum (V : ℝ) (hσ : ∀ i j, 0 ≤ σ i j)
    (hu : Admissible w h u) (hs : Stationary w h σ u) (hv : Admissible w h v) :
    energy w h σ (drive V u) ≤ energy w h σ (drive V v) := by
  rw [drive_energy,drive_energy]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [← sub_nonneg,← difference_energy hu hs hv]
  exact energy_nonneg _ _ hσ _

theorem drive_current (V : ℝ) (a : ℝ) :
    sectionCurrent h σ (drive V u) i a = V * sectionCurrent h σ u i a := by
  simp only [sectionCurrent, drive, integral_const_mul, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- At equal nonzero applied voltages the current ratio is the ratio of
conductances, for almost every section within every full-height strip. -/
theorem section_ratio {τ : Conductivity} {V : ℝ} (hV : V ≠ 0)
    (hσ : ∀ i j, 0 ≤ σ i j) (hτ : ∀ i j, 0 ≤ τ i j)
    (hu : Admissible w h u) (hs : Stationary w h σ u)
    (hv : Admissible w h v) (ht : Stationary w h τ v) (hi : i < w) :
    ∀ᵐ a ∂edge, sectionCurrent h σ (drive V u) i a / sectionCurrent h τ (drive V v) i a =
      conductance w h σ / conductance w h τ := by
  filter_upwards [section_current_eq hσ hu hs hi, section_current_eq hτ hv ht hi] with a h₁ h₂
  rw [drive_current,drive_current,h₁,h₂,mul_div_mul_left _ _ hV]

end Diffraction.Continuum
