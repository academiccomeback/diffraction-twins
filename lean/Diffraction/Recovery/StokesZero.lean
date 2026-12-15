import Diffraction.Recovery.RowExtension

/-!
# The determinant pairing for homogeneous traces

The discrete identity is exact at each positive step. Taking the weak
limits yields the null integral for two arbitrary linewise Sobolev
fields, with the first zero on the vertical ends and the second zero on
the horizontal ends.
-/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Continuum.Stokes
open MeasureTheory Filter Topology Finset

variable {w h : ℕ} {u v : Potential}

theorem discrete_balance (hw : 0 < w) (hh : 0 < h)
    (hu : Linewise w h u) (hx : zeroX w h u) (hv : Linewise w h v)
    {s : ℝ} (hs : 0 < s) (he : s ≤ 1) :
    initial w u v s + (∑ j ∈ range h, upper w h u v s j) = ∑ j ∈ range h, lower w u v s j := by
  let K (j : ℕ) := rowCross w s (previous u.value j) (following h v.dx j) / s
  have step (j : ℕ) (hj : j < h) :
      upper w h u v s j - lower w u v s j = K j - K (j+1) := by
    have hprev (i) (hi : i < w) := (previous_regular hu hi hj).value
    have heq : following h v.dx j = row v.dx j := if_pos hj
    unfold K
    rw [heq]
    exact row_balance hw (hu.xrow hj) (hx j hj) (hv.xrow hj) (following_xrow hv (j+1)) hprev hs he
  have hfirst : initial w u v s = -K 0 := by
    have heq : following h v.dx 0 = row v.dx 0 := if_pos hh
    unfold K
    rw [heq]
    exact first_balance hw (hu.xrow hh) (hx 0 hh) (hv.xrow hh) hs he
  have hlast : K h = 0 := by simp [K,following]
  have heq := sum_congr (s₁ := range h) rfl fun j hj => step j (mem_range.mp hj)
  rw [sum_sub_distrib,sum_range_sub',hlast,sub_zero] at heq
  linarith only [heq,hfirst]

def mixed (w h : ℕ) (f g : Chart) : ℝ :=
  ∑ j ∈ range h, rowPair w (row f j) (row g j)

theorem homogeneous (hw : 0 < w) (hh : 0 < h)
    (hu : Linewise w h u) (hx : zeroX w h u)
    (hv : Linewise w h v) (hy : zeroY w h v) :
    mixed w h u.dx v.dy = mixed w h v.dx u.dy := by
  have a : Tendsto (fun n => ∑ j ∈ range h, upper w h u v (spacing n) j) atTop
      (𝓝 (mixed w h u.dx v.dy)) :=
    tendsto_finsetSum _ fun j hj => upper_limit hu hv hy (mem_range.mp hj)
  have b : Tendsto (fun n => ∑ j ∈ range h, lower w u v (spacing n) j) atTop
      (𝓝 (mixed w h v.dx u.dy)) :=
    tendsto_finsetSum _ fun j hj => lower_limit hu hv (mem_range.mp hj)
  have ha := (initial_limit hh hu hv hy).add a
  simp_rw [zero_add,fun n => discrete_balance hw hh hu hx hv (spacing_pos n) (spacing_le n)] at ha
  exact tendsto_nhds_unique ha b

end Diffraction.Continuum.Stokes

