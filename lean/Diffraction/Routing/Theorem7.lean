import Diffraction.Routing.Optics
import Diffraction.Routing.Wire
import Diffraction.Routing.Gap

/-! Theorem 7 for two or three axes, with a stronger deletion result for
any finite dimension and an explicit projected-coordinate slice bound. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Routing
variable {ι : Type*} [DecidableEq ι] [Fintype ι] {m : ℕ}
  {x : ι} {w : Point ι} {A B : Mask ι}

def fixed (a : ι) (z : ℤ) : Lock ι := fun i => if i = a then some z else none

/-- Fix the fine coordinate z, and the corresponding coarse coordinate
⌊z/(3m)⌋. The result includes slices through the outside thirds. -/
theorem gap_lift_fixed (dim : Fintype.card ι ≤ 3) (hm : 0 < m)
    (hw : ∀ i, 0 < w i) (hb : B ⊆ box w) (a : ι) (ha : a ≠ x)
    (z : ℤ) (hz : 0 ≤ z ∧ z < spread m w a) :
    m * gapIn x Face w (fixed a (z / (3*(m:ℤ)))) B ≤
      gapIn x Corner (spread m w) (fixed a z) (liftMask m B) := by
  have valid : Valid x (spread m w) (fixed a z) := by
    refine ⟨?_,if_neg (Ne.symm ha),?_⟩
    · intro i
      unfold spread
      exact mul_pos (by omega) (hw i)
    · intro i v e
      by_cases h : i = a
      · subst i
        have ev : z = v := by simpa [fixed] using e
        exact ev ▸ hz
      · simp [fixed,h] at e
  have eq : down m (fixed a z) = fixed a (z / (3*(m:ℤ))) := by
    funext i
    by_cases h : i = a <;> simp [fixed,down,h]
  have bound := gap_lift_slice dim hm valid hb
  rwa [eq] at bound

/-- Site-level statement for the cross-tile replacement. -/
structure TileBounds (m : ℕ) (x : ι) (w : Point ι) (A B : Mask ι) : Prop where
  insideA : liftMask m A ⊆ box (spread m w)
  insideB : liftMask m B ⊆ box (spread m w)
  lags : Homometric (liftMask m A) (liftMask m B)
  contacts : Match x (spread m w) (liftMask m A) (liftMask m B)
  deletions : m^(Fintype.card ι-1) * wire x w A ≤ wire x (spread m w) (liftMask m A)
  additions : m * gap x Face w B ≤ gap x Corner (spread m w) (liftMask m B)
  slices : ∀ L, Valid x (spread m w) L →
    m * gapIn x Face w (down m L) B ≤ gapIn x Corner (spread m w) L (liftMask m B)

/-- Theorem 7. The proof also covers a single axis. -/
theorem theorem7 (dim : Fintype.card ι ≤ 3) (hm : 0 < m) (hw : ∀ i, 0 < w i)
    (ha : A ⊆ box w) (hb : B ⊆ box w) (lags : Homometric A B)
    (contacts : Match x w A B) : TileBounds m x w A B :=
  ⟨lift_inside ha, lift_inside hb, homometric_lift hm lags, match_lift hm contacts,
    wire_lift hm x w A, gap_lift dim hm x hw hb,
    fun _ valid => gap_lift_slice dim hm valid hb⟩

end Diffraction.Routing

