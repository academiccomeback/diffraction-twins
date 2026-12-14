import Diffraction.Family.Masks
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Continuum conductance on a rectangle of unit cells

We use the absolutely-continuous-on-lines description of the Sobolev
class. A field supplies a potential and its two partial derivatives on
each closed unit cell in local coordinates. We require square integrability
and the integral representation along almost every horizontal and vertical
line. Neighboring cells have matching traces almost everywhere. The
electrodes fix the two vertical traces, and no value is prescribed on the
other edges.

All integrals below use Lebesgue measure. The outer finite sums partition
the continuous energy along material interfaces. The admissible class
imposes no grid interpolation or finite-dimensional ansatz.
-/

set_option autoImplicit false
noncomputable section
namespace Diffraction.Continuum
open MeasureTheory Finset
open scoped ENNReal

def edge : Measure ℝ := volume.restrict (Set.Icc 0 1)

instance edge_probability : IsProbabilityMeasure edge where
  measure_univ := by simp [edge, Real.volume_Icc]

abbrev cell : Measure (ℝ × ℝ) := edge.prod edge

abbrev Chart := ℕ → ℕ → ℝ × ℝ → ℝ
abbrev Conductivity := ℕ → ℕ → ℝ

structure Potential where
  value : Chart
  dx : Chart
  dy : Chart

/-- Both integrals are finite. On a unit cell this is square integrability. -/
def SquareIntegrable (f : ℝ × ℝ → ℝ) : Prop :=
  Integrable f cell ∧ Integrable (fun z => f z ^ 2) cell

/-- Absolute continuity with the specified derivative on a unit segment. -/
def Along (f d : ℝ → ℝ) : Prop :=
  Integrable d edge ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1,
    f t = f 0 + ∫ x in Set.Icc 0 t, d x

/-- Horizontal slices include the matching interfaces and both electrode traces. -/
structure Horizontal (w : ℕ) (u : Potential) (j : ℕ) (b : ℝ) : Prop where
  along : ∀ i < w, Along (fun a => u.value i j (a,b)) (fun a => u.dx i j (a,b))
  matchEdge : ∀ i, i+1 < w → u.value i j (1,b) = u.value (i+1) j (0,b)
  left : u.value 0 j (0,b) = 0
  right : u.value (w-1) j (1,b) = 1

/-- Vertical slices impose just the matching interfaces. -/
structure Vertical (h : ℕ) (u : Potential) (i : ℕ) (a : ℝ) : Prop where
  along : ∀ j < h, Along (fun b => u.value i j (a,b)) (fun b => u.dy i j (a,b))
  matchEdge : ∀ j, j+1 < h → u.value i j (a,1) = u.value i (j+1) (a,0)

/-- Admissible unit-voltage Sobolev fields, in the linewise formulation. -/
structure Admissible (w h : ℕ) (u : Potential) : Prop where
  square : ∀ i < w, ∀ j < h, SquareIntegrable (u.value i j) ∧
    SquareIntegrable (u.dx i j) ∧ SquareIntegrable (u.dy i j)
  horizontal : ∀ j < h, ∀ᵐ b ∂edge, Horizontal w u j b
  vertical : ∀ i < w, ∀ᵐ a ∂edge, Vertical h u i a

def cellEnergy (u : Potential) (i j : ℕ) : ℝ :=
  ∫ z, (u.dx i j z ^ 2 + u.dy i j z ^ 2) ∂cell

def energy (w h : ℕ) (σ : Conductivity) (u : Potential) : ℝ :=
  ∑ j ∈ range h, ∑ i ∈ range w, σ i j * cellEnergy u i j

/-- Unit potential difference, unit thickness, free top and bottom traces. -/
def conductance (w h : ℕ) (σ : Conductivity) : ℝ :=
  sInf {E | ∃ u : Potential, Admissible w h u ∧ energy w h σ u = E}

variable {w h : ℕ} {u : Potential} {i j : ℕ} {b : ℝ}

/-- The potential increments telescope to one across every good line. -/
theorem Horizontal.total (hline : Horizontal w u j b) (hw : 0 < w) :
    ∑ i ∈ range w, (∫ a, u.dx i j (a,b) ∂edge) = 1 := by
  have step (i : ℕ) (hi : i < w) :
      u.value i j (0,b) + (∫ a, u.dx i j (a,b) ∂edge) = u.value i j (1,b) :=
    ((hline.along i hi).2 1 ⟨zero_le_one, le_rfl⟩).symm
  have upto (m : ℕ) (hm : m < w) :
      ∑ i ∈ range m, (∫ a, u.dx i j (a,b) ∂edge) = u.value m j (0,b) := by
    induction m with
    | zero => simp [hline.left]
    | succ m ih =>
      rw [sum_range_succ, ih (by omega), step m (by omega), hline.matchEdge m hm]
  have hlast : w-1 < w := by omega
  conv_lhs => rw [← Nat.sub_add_cancel hw, sum_range_succ]
  rw [upto _ hlast, step _ hlast, hline.right]

/-- Integration of the horizontal derivative across one complete row. -/
theorem Admissible.row_integral (hu : Admissible w h u) (hw : 0 < w) (hj : j < h) :
    ∑ i ∈ range w, (∫ z, u.dx i j z ∂cell) = 1 := by
  have hi (i : ℕ) (hi : i ∈ range w) : Integrable (u.dx i j) cell :=
    (hu.square i (mem_range.mp hi) j hj).2.1.1
  calc
    _ = ∑ i ∈ range w, ∫ b, ∫ a, u.dx i j (a,b) ∂edge ∂edge :=
      sum_congr rfl fun i hx => integral_prod_symm _ (hi i hx)
    _ = ∫ b, ∑ i ∈ range w, (∫ a, u.dx i j (a,b) ∂edge) ∂edge :=
      (integral_finsetSum (range w)
        (f := fun i b => ∫ a, u.dx i j (a,b) ∂edge)
        fun i hx => (hi i hx).integral_prod_right).symm
    _ = ∫ _ : ℝ, (1 : ℝ) ∂edge := by
      apply integral_congr_ae
      filter_upwards [hu.horizontal j hj] with b hb
      exact hb.total hw
    _ = 1 := by simp

theorem cellEnergy_nonneg (u : Potential) (i j : ℕ) : 0 ≤ cellEnergy u i j :=
  integral_nonneg (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- A tangent-line bound for the squared gradient. -/
theorem Admissible.cell_lower (hu : Admissible w h u) (hi : i < w) (hj : j < h) (c : ℝ) :
    2*c * (∫ z, u.dx i j z ∂cell) - c^2 ≤ cellEnergy u i j := by
  obtain ⟨_,hx,hy⟩ := hu.square i hi j hj
  have h₁ := hx.1.const_mul (2*c)
  have h₂ : Integrable (fun _ : ℝ × ℝ => c^2) cell := integrable_const _
  calc
    _ = ∫ z, (2*c*u.dx i j z - c^2) ∂cell := by
      rw [integral_sub h₁ h₂, integral_const_mul]
      simp
    _ ≤ _ := by
      apply integral_mono (h₁.sub h₂) (hx.2.add hy.2)
      intro z
      change 2*c*u.dx i j z - c^2 ≤ u.dx i j z ^ 2 + u.dy i j z ^ 2
      nlinarith [sq_nonneg (u.dx i j z-c), sq_nonneg (u.dy i j z)]

/-- Every row costs at least `1 / w` in unweighted Dirichlet energy. -/
theorem Admissible.row_lower (hu : Admissible w h u) (hw : 0 < w) (hj : j < h) :
    1 / (w : ℝ) ≤ ∑ i ∈ range w, cellEnergy u i j := by
  have hw' : (w : ℝ) ≠ 0 := by exact_mod_cast hw.ne'
  calc
    _ = ∑ i ∈ range w, (2*(1/(w:ℝ)) * (∫ z, u.dx i j z ∂cell) - (1/(w:ℝ))^2) := by
      rw [sum_sub_distrib, ← mul_sum, hu.row_integral hw hj, sum_const,
        card_range, nsmul_eq_mul]
      field_simp
      ring
    _ ≤ _ := sum_le_sum fun i hi => hu.cell_lower (mem_range.mp hi) hj _

end Diffraction.Continuum
