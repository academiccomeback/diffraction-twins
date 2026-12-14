import Diffraction.Recovery.Detector
import Diffraction.Optics
import Mathlib.Tactic.FinCases

/-!
# The explicit two- and three-dimensional single-edit detectors
-/

set_option autoImplicit false
noncomputable section
namespace Diffraction.Recovery
open Diffraction.Routing (Face Cross box)
open Finset
open scoped Real

variable {D : Type*} [Fintype D]

def lagNumber (s : Site D) : Site D →+ ℤ where
  toFun u := ∑ i, s i * u i
  map_zero' := by simp
  map_add' u v := by simp [mul_add,sum_add_distrib]

def detectorFrequency (s : Site D) (θ : ℝ) : Frequency D :=
  fun i => s i * θ / (2 * π)

theorem frequency_phase (s u : Site D) (θ : ℝ) :
    phasor (detectorFrequency s θ) u =
      Complex.exp ((lagNumber s u : ℂ) * ((θ:ℂ) * Complex.I)) := by
  change Complex.exp _ = Complex.exp ((↑(∑ i, s i * u i) : ℂ) * _)
  unfold detectorFrequency
  apply congrArg Complex.exp
  rw [Int.cast_sum, Finset.sum_mul, Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  push_cast
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

def stride2 (w : Site (Fin 2)) : Site (Fin 2) := ![1,2*w 0-1]
def stride3 (w : Site (Fin 3)) : Site (Fin 3) :=
  ![1,2*w 0-1,(2*w 0-1)*(2*w 1-1)]

theorem stride2_inj {w : Site (Fin 2)} (hw : ∀ i, 0 < w i) :
    Set.InjOn (lagNumber (stride2 w)) {u | SignedRange w u} := by
  intro u hu v hv he
  change SignedRange w u at hu
  change SignedRange w v at hv
  have he' : u 0+(2*w 0-1)*u 1 = v 0+(2*w 0-1)*v 1 := by
    simpa [lagNumber, Fin.sum_univ_two, stride2] using he
  obtain ⟨h₀,h₁⟩ := Diffraction.Optics.split_digit (b := 2*w 0-1)
    (by have := hw 0; omega)
    (by have := hu 0; have := hv 0; omega) (by have := hu 0; have := hv 0; omega) he'
  funext i
  fin_cases i
  · exact h₀
  exact h₁

theorem stride3_inj {w : Site (Fin 3)} (hw : ∀ i, 0 < w i) :
    Set.InjOn (lagNumber (stride3 w)) {u | SignedRange w u} := by
  intro u hu v hv he
  change SignedRange w u at hu
  change SignedRange w v at hv
  have he' : u 0+(2*w 0-1)*(u 1+(2*w 1-1)*u 2) =
      v 0+(2*w 0-1)*(v 1+(2*w 1-1)*v 2) := by
    simpa [lagNumber, Fin.sum_univ_three, stride3,mul_add,mul_assoc,add_assoc] using he
  obtain ⟨h₀,h₁,h₂⟩ := Diffraction.Optics.unique_lag (hw 0) (hw 1)
    (hu 0) (hv 0) (hu 1) (hv 1) he'
  funext i
  fin_cases i
  · exact h₀
  · exact h₁
  exact h₂

def angle : ℝ := Real.arccos (1/16)

theorem angle_cos : Real.cos angle = 1/16 := Real.cos_arccos (by norm_num) (by norm_num)

/-- The same planar detector separates every pair of one-edit measurements. -/
theorem one_angle_plane {w : Site (Fin 2)} {A B : Routing.Mask (Fin 2)}
    (hw : ∀ i, 0 < w i) (h : Routing.Homometric A B)
    (hA : Cross 0 Face w A) (hB : ¬ Cross 0 Face w B)
    (ha : A ⊆ box w) (hb : B ⊆ box w) :
    ∀ x ∈ box w, ∀ y ∈ box w,
      power (toggle (sites A) x) (detectorFrequency (stride2 w) angle) ≠
      power (toggle (sites B) y) (detectorFrequency (stride2 w) angle) :=
  fun _ hx _ hy => detector_separates _ hw (stride2_inj hw) angle_cos
    (fun u => frequency_phase _ u _) h hA hB ha hb hx hy

/-- The padded three-dimensional index has the same noncancellation property. -/
theorem one_angle_volume {w : Site (Fin 3)} {A B : Routing.Mask (Fin 3)}
    (hw : ∀ i, 0 < w i) (h : Routing.Homometric A B)
    (hA : Cross 0 Face w A) (hB : ¬ Cross 0 Face w B)
    (ha : A ⊆ box w) (hb : B ⊆ box w) :
    ∀ x ∈ box w, ∀ y ∈ box w,
      power (toggle (sites A) x) (detectorFrequency (stride3 w) angle) ≠
      power (toggle (sites B) y) (detectorFrequency (stride3 w) angle) :=
  fun _ hx _ hy => detector_separates _ hw (stride3_inj hw) angle_cos
    (fun u => frequency_phase _ u _) h hA hB ha hb hx hy

end Diffraction.Recovery
