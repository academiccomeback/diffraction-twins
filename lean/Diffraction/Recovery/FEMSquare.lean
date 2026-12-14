import Diffraction.Recovery.FEMLines

/-!
# The nodal trial field and its exact energy

Each square is split from its bottom left corner to the opposite
corner. Values are affine on both triangles and have the same trace
along the diagonal.
-/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Continuum
open MeasureTheory Finset

abbrev Nodes := ℕ → ℕ → ℝ

def LeftRight (w h : ℕ) (p : Nodes) : Prop := ∀ j ≤ h, p 0 j = 0 ∧ p w j = 1
def BottomTop (w h : ℕ) (p : Nodes) : Prop := ∀ i ≤ w, p i 0 = 0 ∧ p i h = 1

def stepX (p : Nodes) (i j : ℕ) := p (i+1) j - p i j
def stepY (p : Nodes) (i j : ℕ) := p i (j+1) - p i j

/-- A piecewise affine nodal interpolant on the unit-square charts. -/
def triangle (p : Nodes) : Potential where
  value i j z := p i j + stepX p i j * z.1 + stepY p i j * z.2 +
    (stepX p i (j+1) - stepX p i j) * min z.1 z.2
  dx i j z := ramp (stepX p i j) (stepX p i (j+1)) z.1 z.2
  dy i j z := ramp (stepY p i j) (stepY p (i+1) j) z.2 z.1

variable {w h : ℕ} {p : Nodes} {t : ℝ}

theorem triangle_square (p : Nodes) (i j : ℕ) :
    SquareIntegrable ((triangle p).value i j) ∧
    SquareIntegrable ((triangle p).dx i j) ∧ SquareIntegrable ((triangle p).dy i j) := by
  refine ⟨square_continuous ?_, ⟨?_,?_⟩, ⟨?_,?_⟩⟩
  · unfold triangle
    fun_prop
  · exact ramp_integrable measurable_fst measurable_snd _ _
  · simp only [triangle,ramp_sq]
    exact ramp_integrable measurable_fst measurable_snd _ _
  · exact ramp_integrable measurable_snd measurable_fst _ _
  · simp only [triangle,ramp_sq]
    exact ramp_integrable measurable_snd measurable_fst _ _

theorem triangle_horizontal (hw : 0 < w) (hp : LeftRight w h p)
    {j : ℕ} (hj : j < h) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Horizontal w (triangle p) j t := by
  constructor
  · intro i _
    refine ⟨ramp_integrable measurable_id measurable_const _ _,?_⟩
    intro s hs
    simp only [triangle,integral_ramp _ _ hs.1 ht.1,min_eq_left ht.1]
    ring
  · intro i _
    simp only [triangle,stepX,stepY,min_eq_right ht.2,min_eq_left ht.1]
    ring
  · simp only [triangle,stepX,stepY,min_eq_left ht.1,(hp j hj.le).1,(hp (j+1) hj).1]
    ring
  · simp only [triangle,stepX,stepY,min_eq_right ht.2,Nat.sub_add_cancel hw,
      (hp j hj.le).2,(hp (j+1) hj).2]
    ring

theorem triangle_vertical (p : Nodes) (i h : ℕ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Vertical h (triangle p) i t := by
  constructor
  · intro j _
    refine ⟨ramp_integrable measurable_id measurable_const _ _,?_⟩
    intro s hs
    simp only [triangle,integral_ramp _ _ hs.1 ht.1,min_eq_right ht.1,
      min_comm t s,stepX,stepY]
    ring
  · intro j _
    simp only [triangle,stepX,stepY,min_eq_left ht.2,min_eq_right ht.1]
    ring

theorem triangle_admissible (hw : 0 < w) (hp : LeftRight w h p) :
    Admissible w h (triangle p) where
  square := fun i _ j _ => triangle_square p i j
  horizontal := fun _ hj => edge_ae.mono (fun _ ht => triangle_horizontal hw hp hj ht)
  vertical := fun i _ => edge_ae.mono (fun _ ht => triangle_vertical p i h ht)

/-- Four squared edge differences, counted in cyclic order. -/
def edgeSquares {R : Type*} [CommRing R] (a b c d : R) : R :=
  (a-b)^2 + (b-d)^2 + (d-c)^2 + (c-a)^2

theorem triangle_energy (p : Nodes) (i j : ℕ) :
    cellEnergy (triangle p) i j =
      edgeSquares (p i j) (p (i+1) j) (p i (j+1)) (p (i+1) (j+1)) / 2 := by
  obtain ⟨_,hx,hy⟩ := triangle_square p i j
  rw [cellEnergy, integral_add hx.2 hy.2]
  simp only [triangle,ramp_sq,ramp_mean_xy,ramp_mean_yx,stepX,stepY,edgeSquares]
  ring

theorem trial_upper {σ : Conductivity} (hw : 0 < w) (hp : LeftRight w h p)
    (hσ : ∀ i j, 0 ≤ σ i j) :
    conductance w h σ ≤ energy w h σ (triangle p) :=
  conductance_le hσ (triangle_admissible hw hp)

end Diffraction.Continuum
