import Diffraction.Family.SmallRows
import Diffraction.Family.SmallRun

/-! The planar solid-row test through area 36. The unique class is the
width-12, height-three member of the repeating construction. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Family
open General Routing Enumeration.Manifest Diffraction.Family.Small Three

theorem small_seed : Design 12 3 (A 1 1) (B 1 1) := by
  have d : Admissible 12 1 (A 1 1) (B 1 1) := width_example 1
  refine ⟨d.boxA,d.boxB,d.binaryA,d.binaryB,d.ends,d.homometric,d.full,?_⟩
  obtain ⟨x,hx⟩ := Finset.card_pos.mp
    (show 0 < (emptyColumns 12 (B 1 1)).card by rw [d.empty]; decide)
  exact ⟨x,(empty_iff d.boxB x).mp hx⟩

theorem small_unique {w h : ℕ} {p q : XY} (d : Design w h p q) (area : w*h ≤ 36) :
    w = 12 ∧ h = 3 ∧ SameClass w p q (A 1 1) (B 1 1) := by
  obtain ⟨height,width⟩ := Small.trim verified36 tasks36 d.situation area
  subst h
  obtain ⟨eq,cl⟩ := three_rows d width
  exact ⟨eq,rfl,cl⟩

theorem small_mask_unique {w h : ℕ} {M N : Routing.Mask Axis}
    (d : Situation w h M N) (area : w*h ≤ 36) :
    w = 12 ∧ h = 3 ∧ SameClass w (asPlane M) (asPlane N) (A 1 1) (B 1 1) :=
  small_unique d.design area

theorem small_shape {w h : ℕ} (area : w*h ≤ 36) :
    (∃ M N, Situation w h M N) ↔ w = 12 ∧ h = 3 := by
  constructor
  · rintro ⟨M,N,d⟩
    have g := small_mask_unique d area
    exact ⟨g.1,g.2.1⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨_,_,small_seed.situation⟩

end Diffraction.Family
