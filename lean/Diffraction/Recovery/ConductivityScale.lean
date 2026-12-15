import Diffraction.Recovery.ContinuumTrial

/-!
# Uniform rescaling of the conductivity

Both phases are scaled together. The energy identity holds at every
competitor, so the same law holds at the infimum.
-/

set_option autoImplicit false
noncomputable section
namespace Diffraction.Continuum
open Finset

variable {w h : ℕ} {σ τ : Conductivity} {a : ℝ}

/-- Multiply both material conductivities by the same factor. -/
def rescale (a : ℝ) (σ : Conductivity) : Conductivity := fun i j => a * σ i j

theorem energy_rescale (w h : ℕ) (σ : Conductivity) (u : Potential) (a : ℝ) :
    energy w h (rescale a σ) u = a * energy w h σ u := by
  simp only [energy, rescale, mul_sum, mul_assoc]

theorem conductance_rescale (hw : 0 < w) (hσ : ∀ i j, 0 ≤ σ i j) (ha : 0 < a) :
    conductance w h (rescale a σ) = a * conductance w h σ := by
  apply le_antisymm
  · rw [← div_le_iff₀' ha]
    apply le_conductance hw
    intro u hu
    rw [div_le_iff₀' ha, ← energy_rescale]
    exact conductance_le (fun i j => mul_nonneg ha.le (hσ i j)) hu
  · apply le_conductance hw
    intro u hu
    rw [energy_rescale]
    exact mul_le_mul_of_nonneg_left (conductance_le hσ hu) ha.le

theorem ratio_rescale (hw : 0 < w) (hσ : ∀ i j, 0 ≤ σ i j) (hτ : ∀ i j, 0 ≤ τ i j)
    (ha : 0 < a) :
    conductance w h (rescale a σ) / conductance w h (rescale a τ) =
      conductance w h σ / conductance w h τ := by
  rw [conductance_rescale hw hσ ha, conductance_rescale hw hτ ha, mul_div_mul_left _ _ ha.ne']

end Diffraction.Continuum

