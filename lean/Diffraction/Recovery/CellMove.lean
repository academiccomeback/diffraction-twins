import Diffraction.Recovery.StepLimit
import Diffraction.Recovery.SquareLimit

/-!
# Vertical translation across one cell boundary

The two pieces of a translated cell are kept separate. Their measures
and square-integrability properties follow from ordinary translations.
-/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Continuum.Stokes
open MeasureTheory Filter

def mirror (f : PlaneFn) (z : ℝ × ℝ) := f (z.1,1-z.2)

def up (s : ℝ) (f g : PlaneFn) (z : ℝ × ℝ) :=
  stack (fun t => f (z.1,t)) (fun t => g (z.1,t)) (z.2+s)

def down (s : ℝ) (f g : PlaneFn) := mirror (up s (mirror f) (mirror g))

def forward (s : ℝ) (f g : PlaneFn) (z : ℝ × ℝ) := (up s f g z - f z)/s

def backward (s : ℝ) (f g : PlaneFn) (z : ℝ × ℝ) := (f z - down s f g z)/s

variable {s : ℝ} {f g : PlaneFn}

theorem up_first (f g : PlaneFn) {z : ℝ × ℝ} (hz : z.2 ≤ 1-s) :
    up s f g z = f (z.1,z.2+s) := if_pos (by linarith)

theorem up_last (f g : PlaneFn) {z : ℝ × ℝ} (hz : 1-s < z.2) :
    up s f g z = g (z.1,z.2+(s-1)) := by
  simp only [up,stack,if_neg (show ¬z.2+s ≤ 1 by linarith)]
  rw [add_sub_assoc]

theorem down_first (f g : PlaneFn) {z : ℝ × ℝ} (hz : s ≤ z.2) :
    down s f g z = f (z.1,z.2+(-s)) := by
  change up s (mirror f) (mirror g) (z.1,1-z.2) = _
  rw [up_first _ _ (sub_le_sub_left hz 1)]
  simp only [mirror]
  rw [show 1-(1-z.2+s) = z.2+(-s) by ring]

theorem down_last (f g : PlaneFn) {z : ℝ × ℝ} (hz : z.2 < s) :
    down s f g z = g (z.1,z.2+(1-s)) := by
  change up s (mirror f) (mirror g) (z.1,1-z.2) = _
  rw [up_last _ _ (sub_lt_sub_left hz 1)]
  simp only [mirror]
  rw [show 1-(1-z.2+(s-1)) = z.2+(1-s) by ring]

theorem mirror_square (hf : SquareIntegrable f) : SquareIntegrable (mirror f) :=
  ⟨cell_reflect.integrable_comp_of_integrable hf.1,cell_reflect.integrable_comp_of_integrable hf.2⟩

theorem band_strict {a b : ℝ} :
    ∀ᵐ z ∂band a b, a < z.2 ∧ z.2 < b := by
  rw [band,seg,← Measure.restrict_congr_set Ioo_ae_eq_Icc,edge,Measure.prod_restrict]
  exact (ae_restrict_mem (measurableSet_Icc.prod measurableSet_Ioo)).mono fun _ h => h.2

theorem up_integrable (hf : Integrable f cell) (hg : Integrable g cell)
    (hs : 0 < s) (he : s ≤ 1) : Integrable (up s f g) cell := by
  have a := band_move (a := 0) (b := 1-s) (zero_add s) (sub_add_cancel 1 s)
  have b := band_move (a := 1-s) (b := 1) (s := s-1) (c := 0) (d := s) (by ring) (by ring)
  have a' := a.integrable_comp_of_integrable (hf.mono_measure (band_mono hs.le le_rfl))
  have b' := b.integrable_comp_of_integrable (hg.mono_measure (band_mono le_rfl he))
  rw [show cell = band 0 (1-s) + band (1-s) 1 from
    band_split (sub_nonneg.mpr he) (sub_le_self 1 hs.le)]
  refine Integrable.add_measure (a'.congr ?_) (b'.congr ?_)
  · filter_upwards [band_ae 0 (1-s)] with z hz
    exact (up_first f g hz.2).symm
  · filter_upwards [band_strict] with z hz
    exact (up_last f g hz.1).symm

theorem up_square (hf : SquareIntegrable f) (hg : SquareIntegrable g)
    (hs : 0 < s) (he : s ≤ 1) : SquareIntegrable (up s f g) := by
  refine ⟨up_integrable hf.1 hg.1 hs he, ?_⟩
  have eq : (fun z => up s f g z ^ 2) = up s (fun z => f z ^ 2) (fun z => g z ^ 2) := by
    funext z
    unfold up stack
    split <;> rfl
  rw [eq]
  exact up_integrable hf.2 hg.2 hs he

theorem down_square (hf : SquareIntegrable f) (hg : SquareIntegrable g)
    (hs : 0 < s) (he : s ≤ 1) : SquareIntegrable (down s f g) :=
  mirror_square (up_square (mirror_square hf) (mirror_square hg) hs he)

theorem forward_square (hf : SquareIntegrable f) (hg : SquareIntegrable g)
    (hs : 0 < s) (he : s ≤ 1) : SquareIntegrable (forward s f g) := by
  unfold forward
  simpa only [sub_eq_add_neg,neg_mul,div_eq_inv_mul,mul_add,mul_neg] using
    (up_square hf hg hs he).linear hf s⁻¹ (-s⁻¹)

theorem backward_square (hf : SquareIntegrable f) (hg : SquareIntegrable g)
    (hs : 0 < s) (he : s ≤ 1) : SquareIntegrable (backward s f g) := by
  unfold backward
  simpa only [sub_eq_add_neg,neg_mul,div_eq_inv_mul,mul_add,mul_neg] using
    hf.linear (down_square hf hg hs he) s⁻¹ (-s⁻¹)

end Diffraction.Continuum.Stokes

