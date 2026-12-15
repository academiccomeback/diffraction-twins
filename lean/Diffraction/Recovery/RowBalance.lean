import Diffraction.Recovery.HorizontalParts

/-!
# Exact row balance for finite differences

Interior strip integrals cancel at neighboring rows. A reflected copy
of the first row and a zero extension of the second field supply the
bottom correction, whose weak limit is zero.
-/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Continuum.Stokes
open MeasureTheory Filter Finset

def rowCross (w : ℕ) (s : ℝ) (f e : Row) : ℝ := ∑ i ∈ range w, cross s (f i) (e i)

def rowForward (w : ℕ) (s : ℝ) (d g q : Row) : ℝ :=
  rowPair w d fun i => forward s (g i) (q i)

def rowBackward (w : ℕ) (s : ℝ) (e f p : Row) : ℝ :=
  rowPair w e fun i => backward s (f i) (p i)

variable {w : ℕ} {f d g e p q r : Row} {s : ℝ}

theorem row_balance (hw : 0 < w) (hf : XRow w f d) (hz : grounded w f)
    (hg : XRow w g e) (hq : XRow w q r) (hp : ∀ i < w, SquareIntegrable (p i))
    (hs : 0 < s) (he : s ≤ 1) :
    rowForward w s d g q - rowBackward w s e f p =
      rowCross w s p e / s - rowCross w s f r / s := by
  have hfor : rowForward w s d g q = (rowPair w d (liftRow s g q) - rowPair w d g) / s := by
    unfold rowForward rowPair liftRow
    rw [← sum_sub_distrib,sum_div]
    exact sum_congr rfl fun i hi => forward_integral (hf.deriv i (mem_range.mp hi))
      (hg.value i (mem_range.mp hi)) (hq.value i (mem_range.mp hi)) hs he
  rw [hfor,hf.parts hw (hg.up hq hs he) hz,hf.parts hw hg hz]
  unfold rowBackward rowPair liftRow rowCross
  rw [← sum_neg_distrib,← sum_neg_distrib,← sum_sub_distrib,sum_div,sum_div,sum_div,
    ← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  replace hi := mem_range.mp hi
  rw [backward_integral (hf.value i hi) (hg.deriv i hi) (hp i hi) hs he,
    up_adjoint (hf.value i hi) (hg.deriv i hi) (hq.deriv i hi) hs he,
    down_adjoint (hf.value i hi) (hg.deriv i hi) (hp i hi) hs he]
  ring

theorem empty_row (w : ℕ) : XRow w 0 0 := by
  have hz (i : ℕ) : SquareIntegrable ((0:Row) i) := square_continuous continuous_const
  refine ⟨fun i _ => hz i,fun i _ => hz i,ae_of_all edge fun y => ?_⟩
  exact ⟨fun i _ => ⟨integrable_const _,fun t _ => by simp⟩,fun _ _ => rfl⟩

@[simp] theorem rowCross_zero (w : ℕ) (s : ℝ) (f : Row) : rowCross w s f 0 = 0 := by
  simp [rowCross,cross]

@[simp] theorem rowPair_zero (w : ℕ) (d : Row) : rowPair w d 0 = 0 := by
  simp [rowPair]

theorem first_balance (hw : 0 < w) (hf : XRow w f d) (hz : grounded w f)
    (hg : XRow w g e) (hs : 0 < s) (he : s ≤ 1) :
    rowForward w s (reflectRow d) 0 g = -(rowCross w s (reflectRow f) e / s) := by
  have hh := row_balance hw hf.reflect hz.reflect (empty_row w) hg (empty_row w).value hs he
  simpa only [rowBackward, rowPair, Pi.zero_apply,zero_mul,integral_zero,sum_const_zero,
    rowCross_zero,zero_div,sub_zero,zero_sub] using hh

end Diffraction.Continuum.Stokes

