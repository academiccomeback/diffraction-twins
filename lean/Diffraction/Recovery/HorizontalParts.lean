import Diffraction.Recovery.CellAdjoint

/-!
# Horizontal integration by parts on a row of cells
-/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Continuum.Stokes
open MeasureTheory Filter Finset

abbrev Row := ℕ → PlaneFn

structure RowLine (w : ℕ) (f d : Row) (y : ℝ) : Prop where
  along : ∀ i < w, Along (fun x => f i (x,y)) (fun x => d i (x,y))
  matchEdge : ∀ i, i+1 < w → f i (1,y) = f (i+1) (0,y)

structure XRow (w : ℕ) (f d : Row) : Prop where
  value : ∀ i < w, SquareIntegrable (f i)
  deriv : ∀ i < w, SquareIntegrable (d i)
  lines : ∀ᵐ y ∂edge, RowLine w f d y

def grounded (w : ℕ) (f : Row) : Prop :=
  ∀ᵐ y ∂edge, f 0 (0,y) = 0 ∧ f (w-1) (1,y) = 0

def rowPair (w : ℕ) (f g : Row) := ∑ i ∈ range w, ∫ z, f i z*g i z ∂cell

def linePair (w : ℕ) (f g : Row) (y : ℝ) :=
  ∑ i ∈ range w, ∫ x, f i (x,y)*g i (x,y) ∂edge

variable {w : ℕ} {f d g e : Row} {y s : ℝ}

theorem RowLine.parts (hw : 0 < w) (hf : RowLine w f d y) (hg : RowLine w g e y)
    (h₀ : f 0 (0,y) = 0) (h₁ : f (w-1) (1,y) = 0) :
    linePair w d g y = -linePair w f e y := by
  have he (i : ℕ) (hi : i < w) := (hf.along i hi).parts (hg.along i hi)
  have step (k : ℕ) (hk : k < w) :
      linePair k d g y + linePair k f e y = f k (0,y)*g k (0,y) := by
    induction k with
    | zero => simp [linePair,h₀]
    | succ k ih =>
      have hh := ih (by omega)
      have he' := he k (by omega)
      rw [hf.matchEdge _ hk,hg.matchEdge _ hk] at he'
      simp only [linePair,sum_range_succ] at hh ⊢
      linarith only [hh,he']
  have ht : w-1 < w := by omega
  have ha := step (w-1) ht
  have hb := he _ ht
  rw [h₁] at hb
  rw [show w = (w-1)+1 by omega]
  simp only [linePair,sum_range_succ] at ha ⊢
  linarith only [ha,hb]

theorem transport_pair (hf : ∀ i < w, SquareIntegrable (f i)) (hg : ∀ i < w, SquareIntegrable (g i)) :
    Integrable (linePair w f g) edge ∧ rowPair w f g = ∫ y, linePair w f g y ∂edge := by
  have hi (i : ℕ) (h : i ∈ range w) := (hf i (mem_range.mp h)).mul (hg i (mem_range.mp h))
  unfold linePair rowPair
  refine ⟨integrable_finsetSum _ (fun i h => (hi i h).integral_prod_right),?_⟩
  rw [integral_finsetSum _ (fun i h => (hi i h).integral_prod_right)]
  exact sum_congr rfl fun i h => integral_prod_symm _ (hi i h)

theorem XRow.parts (hw : 0 < w) (hf : XRow w f d) (hg : XRow w g e) (hz : grounded w f) :
    rowPair w d g = -rowPair w f e := by
  rw [(transport_pair hf.deriv hg.value).2,(transport_pair hf.value hg.deriv).2,← integral_neg]
  apply integral_congr_ae
  filter_upwards [hf.lines,hg.lines,hz] with y hy hy' h
  exact hy.parts hw hy' h.1 h.2

def liftRow (s : ℝ) (f g : Row) : Row := fun i => up s (f i) (g i)
def reflectRow (f : Row) : Row := fun i => mirror (f i)

theorem XRow.reflect (hf : XRow w f d) : XRow w (reflectRow f) (reflectRow d) :=
  ⟨fun i hi => mirror_square (hf.value i hi), fun i hi => mirror_square (hf.deriv i hi),
    (unit_reflect.quasiMeasurePreserving.ae hf.lines).mono fun _ h => ⟨h.along,h.matchEdge⟩⟩

theorem grounded.reflect (hf : grounded w f) : grounded w (reflectRow f) :=
  unit_reflect.quasiMeasurePreserving.ae hf

theorem XRow.up (hf : XRow w f d) (hg : XRow w g e) (hs : 0 < s) (he : s ≤ 1) :
    XRow w (liftRow s f g) (liftRow s d e) := by
  refine ⟨fun i hi => up_square (hf.value i hi) (hg.value i hi) hs he,
    fun i hi => up_square (hf.deriv i hi) (hg.deriv i hi) hs he,?_⟩
  have a := seg_move (a := 0) (b := 1-s) (zero_add s) (sub_add_cancel 1 s)
  have b := seg_move (a := 1-s) (b := 1) (s := s-1) (c := 0) (d := s) (by ring) (by ring)
  have ha := a.quasiMeasurePreserving.ae
    (hf.lines.filter_mono (ae_mono (seg_mono hs.le le_rfl)))
  have hb := b.quasiMeasurePreserving.ae
    (hg.lines.filter_mono (ae_mono (seg_mono le_rfl he)))
  rw [show edge = seg 0 (1-s) + seg (1-s) 1 from
    seg_split (sub_nonneg.mpr he) (sub_le_self 1 hs.le),ae_add_measure_iff]
  constructor
  · filter_upwards [ha,seg_ae 0 (1-s)] with y hy ht
    have hm : y+s ≤ 1 := by linarith [ht.2]
    constructor
    · intro i hi
      simpa only [liftRow,Stokes.up,stack,if_pos hm] using hy.along i hi
    · intro i hi
      simpa only [liftRow,Stokes.up,stack,if_pos hm] using hy.matchEdge i hi
  · filter_upwards [hb,seg_strict (1-s) 1] with y hy ht
    have hm : ¬y+s ≤ 1 := by linarith
    constructor
    · intro i hi
      simpa only [liftRow,Stokes.up,stack,if_neg hm,add_sub_assoc] using hy.along i hi
    · intro i hi
      simpa only [liftRow,Stokes.up,stack,if_neg hm,add_sub_assoc] using hy.matchEdge i hi

end Diffraction.Continuum.Stokes

