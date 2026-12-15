import Diffraction.Recovery.Sobolev

/-!
# Extension past the insulating and grounded boundaries

Reflect the first field through the bottom and extend the second by
zero. At the bottom and top, the zero traces of the second field make
the extra vertical segments continuous.
-/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Continuum.Stokes
open MeasureTheory Filter Topology Finset

def previous (f : Chart) : ℕ → Row
  | 0 => reflectRow (row f 0)
  | j+1 => row f j

def previousY (f : Chart) : ℕ → Row
  | 0 => fun i z => -mirror (f i 0) z
  | j+1 => row f j

def following (h : ℕ) (f : Chart) (j : ℕ) : Row := if j < h then row f j else 0

variable {w h i j : ℕ} {u v : Potential}

theorem empty_regular : Regular 0 0 := by
  refine ⟨square_continuous continuous_const,square_continuous continuous_const,
    ae_of_all edge fun x => ?_⟩
  exact ⟨integrable_const _,fun y _ => by simp⟩

theorem previous_regular (hu : Linewise w h u) (hi : i < w) (hj : j < h) :
    Regular (previous u.value j i) (previousY u.dy j i) := by
  cases j with
  | zero => exact (hu.regular hi hj).reverse
  | succ j => exact hu.regular hi (show j < h by omega)

theorem previous_match (hu : Linewise w h u) (hi : i < w) (hj : j < h) :
    ∀ᵐ x ∂edge, u.value i j (x,0) = previous u.value j i (x,1) := by
  cases j with
  | zero => simp [previous,reflectRow,mirror,row]
  | succ j =>
    filter_upwards [hu.vertical i hi] with x hx
    exact (hx.matchEdge j hj).symm

theorem following_regular (hv : Linewise w h v) (hi : i < w) (k : ℕ) :
    Regular (following h v.value k i) (following h v.dy k i) := by
  unfold following
  split
  · exact hv.regular hi (by assumption)
  exact empty_regular

theorem following_match (hv : Linewise w h v) (hz : zeroY w h v) (hi : i < w) (hj : j < h) :
    ∀ᵐ x ∂edge, v.value i j (x,1) = following h v.value (j+1) i (x,0) := by
  unfold following
  split
  next hk =>
    filter_upwards [hv.vertical i hi] with x hx
    exact hx.matchEdge j hk
  next hk =>
    filter_upwards [hz i hi] with x hx
    rw [show j = h-1 by omega]
    exact hx.2

theorem following_xrow (hv : Linewise w h v) (k : ℕ) :
    XRow w (following h v.value k) (following h v.dx k) := by
  unfold following
  split
  · exact hv.xrow (by assumption)
  exact empty_row w

def upper (w h : ℕ) (u v : Potential) (s : ℝ) (j : ℕ) :=
  rowForward w s (row u.dx j) (row v.value j) (following h v.value (j+1))

def lower (w : ℕ) (u v : Potential) (s : ℝ) (j : ℕ) :=
  rowBackward w s (row v.dx j) (row u.value j) (previous u.value j)

def initial (w : ℕ) (u v : Potential) (s : ℝ) :=
  rowForward w s (reflectRow (row u.dx 0)) 0 (row v.value 0)

theorem upper_limit (hu : Linewise w h u) (hv : Linewise w h v) (hz : zeroY w h v) (hj : j < h) :
    Tendsto (fun n => upper w h u v (spacing n) j) atTop
      (𝓝 (rowPair w (row u.dx j) (row v.dy j))) := by
  refine tendsto_finsetSum _ fun i hi => ?_
  replace hi := mem_range.mp hi
  exact weak_forward (hv.regular hi hj) (following_regular hv hi (j+1)) (hu.square i hi j hj).2.1
    (following_match hv hz hi hj)

theorem lower_limit (hu : Linewise w h u) (hv : Linewise w h v) (hj : j < h) :
    Tendsto (fun n => lower w u v (spacing n) j) atTop
      (𝓝 (rowPair w (row v.dx j) (row u.dy j))) := by
  refine tendsto_finsetSum _ fun i hi => ?_
  replace hi := mem_range.mp hi
  exact weak_backward (hu.regular hi hj) (previous_regular hu hi hj) (hv.square i hi j hj).2.1
    (previous_match hu hi hj)

theorem initial_limit (hh : 0 < h) (hu : Linewise w h u) (hv : Linewise w h v) (hz : zeroY w h v) :
    Tendsto (fun n => initial w u v (spacing n)) atTop (𝓝 0) := by
  rw [← rowPair_zero w (reflectRow (row u.dx 0))]
  refine tendsto_finsetSum _ fun i hi => ?_
  replace hi := mem_range.mp hi
  exact weak_forward empty_regular (hv.regular hi hh) (mirror_square (hu.square i hi 0 hh).2.1)
    ((hz i hi).mono fun _ hx => hx.1.symm)

end Diffraction.Continuum.Stokes

