import Diffraction.General.Separation
import Diffraction.General.Horizontal
import Diffraction.General.Vertical
import Diffraction.General.Fourier

set_option autoImplicit false
noncomputable section
namespace Diffraction.General
open AddMonoidAlgebra Finset
open scoped Pointwise


/-! # Arbitrary budgets, with one clean output

A label is a source bit paired with *any* set of at most k distinct
sites in the w by h rectangle. The clean labels are merged only at
the decoder output. The separation statement still compares each
of them to every changed candidate. -/
open scoped Real
variable {k w h n : ℕ}

abbrev Label (w h k : ℕ) := Bool × ↥(possible w h k)

instance nonemptyLabels : Nonempty (Label w h k) :=
  ⟨false, ∅, possible_iff.mpr ⟨by simp [inside],by simp⟩⟩

def clean (a : Label w h k) : Prop := a.2.val = ∅

def signal (p : Bool → XY) (a : Label w h k) :=
  gridIntensity w h (editedMask (p a.1) a.2.val)

theorem label_distinguish {a b : Label w h k} (h : a ≠ b) (e : ¬(clean a ∧ clean b)) :
    distinguish a.1 b.1 a.2.val b.2.val := by
  constructor
  · by_contra! bad
    exact h (Prod.ext bad.1 (Subtype.ext bad.2))
  · by_contra! bad
    exact e bad

/-- End-to-end specification. The decoder is the finite nearest-candidate
rule defined in Fourier. It returns none for either clean input. -/
structure Design (w h k : ℕ) (p : Bool → XY) : Prop where
  binary : ∀ b, Binary (p b)
  box : ∀ b, InBox w h (p b)
  contacts : ∀ x y : ℤ, x = 0 ∨ x = (w:ℤ)-1 → atXY (p false) x y = atXY (p true) x y
  diffraction : ∀ u v, intensity (p false) u v = intensity (p true) u v
  wire : ∀ E ∈ possible w h k, Barrier.crosses (occupied (editedMask (p false) E)) w
  gap : ∀ E ∈ possible w h k, ¬ Family.diagCrosses (occupied (editedMask (p true) E)) w
  separation : ∀ a b : Label w h k, a ≠ b → ¬(clean a ∧ clean b) →
    √2 * k < rms (signal p a) (signal p b)
  correct : ∀ (a : Label w h k) (reading : Grid w h → ℝ),
    rms reading (signal p a) ≤ (k : ℝ) / √2 →
    decode (signal (k:=k) p) clean reading = report clean a

theorem design_of_words (hk : 0 < k) (hn : k < n) (d s : Word n) (endpoints : Ends d false)
    (hd : HGood k d) (hs : VGood k s) : Design (12*n) (9*n) k (fun b => mask b d s) := by
  have hsep : ∀ a b : Label (12*n) (9*n) k, a ≠ b → ¬(clean a ∧ clean b) →
      √2 * k < rms (signal (fun i => mask i d s) a) (signal (fun i => mask i d s) b) := by
    intro a b hne hc
    apply grid_separation (by omega) (by omega)
    · exact edited_box (mask_box _ _ _) (possible_iff.mp a.2.property).1
    · exact edited_box (mask_box _ _ _) (possible_iff.mp b.2.property).1
    · exact grid_energy (by omega) d s hd hs _ _ a.2.property b.2.property
        (label_distinguish hne hc)
  refine ⟨fun b => mask_binary b d s,fun b => mask_box b d s,?_,
    intensity_eq_iff.mpr (corr_mask d s),?_,?_,hsep,?_⟩
  · intro x y e
    exact mask_identical_contacts d s endpoints (by omega) (by omega) y
  · exact fun _ e => conductor hk d s hs (possible_iff.mp e).2
  · exact fun _ e => insulator hn d s (possible_iff.mp e).2
  · exact fun _ _ noise => decode_correct hsep noise

/-- Theorem 11. Only positivity of the requested edit budget is assumed. -/
theorem theorem11 (k : ℕ) (hk : 0 < k) :
    ∃ (w h : ℕ) (p : Bool → XY), 0 < w ∧ 0 < h ∧ w*h = 108*(1024*k)^2 ∧ Design w h k p := by
  obtain ⟨d,hd,hD⟩ := horizontal_exists k hk
  obtain ⟨s,_,hS⟩ := vertical_exists k hk
  exact ⟨12*(1024*k),9*(1024*k),fun b => mask b d s,by omega,by omega,by ring,
    design_of_words hk (by omega) d s hd hD hS⟩

end Diffraction.General
