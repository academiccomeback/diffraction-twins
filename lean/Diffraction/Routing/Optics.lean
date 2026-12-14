import Diffraction.Routing.Basic

/-! The tiled masks have the same ordered displacement counts and agree
site by site on the two scaled electrodes. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Routing
open Finset
variable {ι : Type*} [Fintype ι] {x : ι} {w : Point ι} {m : ℕ} {A B : Mask ι}

def correlation (A : Mask ι) (d : Point ι) : ℕ :=
  ((A ×ˢ A).filter fun z => d = z.1 - z.2).card

def Homometric (A B : Mask ι) : Prop := ∀ d, correlation A d = correlation B d

def Match (x : ι) (w : Point ι) (A B : Mask ι) : Prop :=
  ∀ p, p x = 0 ∨ p x + 1 = w x → (p ∈ A ↔ p ∈ B)

private theorem sum_lag (h : Homometric A B) (f : Point ι → ℕ) :
    (∑ p ∈ A, ∑ q ∈ A, f (p-q)) = ∑ p ∈ B, ∑ q ∈ B, f (p-q) := by
  let lag : Point ι × Point ι → Point ι := fun z => z.1-z.2
  have e : (A ×ˢ A).val.map lag = (B ×ˢ B).val.map lag := by
    apply Multiset.ext.mpr
    intro d
    rw [Multiset.count_map, Multiset.count_map]
    exact h d
  have e' := congrArg (fun l : Multiset (Point ι) => (l.map f).sum) e
  rw [Multiset.map_map, Multiset.map_map] at e'
  change (∑ z ∈ A ×ˢ A, (f ∘ lag) z) = ∑ z ∈ B ×ˢ B, (f ∘ lag) z at e'
  rw [sum_product, sum_product] at e'
  exact e'

variable [DecidableEq ι]

private theorem expand_corr (hm : 0 < m) (A : Mask ι) (d : Point ι) :
    correlation (liftMask m A) d =
      ∑ p ∈ A, ∑ q ∈ A, ∑ u ∈ tile ι m, ∑ v ∈ tile ι m,
        if d = spread m (p-q) + (u-v) then 1 else 0 := by
  rw [correlation, card_filter, sum_product]
  unfold liftMask
  simp_rw [sum_image (place_injOn hm A), sum_product]
  apply sum_congr rfl
  intro p _
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  have e : place m p u - place m q v = spread m (p-q) + (u-v) := by
    funext i
    simp only [place, spread, Pi.sub_apply, Pi.add_apply]
    ring
  rw [e]

/-- Equality of the actual displacement counts, with no periodization. -/
theorem homometric_lift (hm : 0 < m) (h : Homometric A B) :
    Homometric (liftMask m A) (liftMask m B) := by
  intro d
  rw [expand_corr hm, expand_corr hm]
  exact sum_lag h (fun t => ∑ u ∈ tile ι m, ∑ v ∈ tile ι m,
    if d = spread m t + (u-v) then 1 else 0)

theorem coarse_electrode (hm : 0 < m) {p u : Point ι} (hu : u ∈ tile ι m)
    (h : place m p u x = 0 ∨ place m p u x + 1 = spread m w x) :
    p x = 0 ∨ p x + 1 = w x := by
  have hi := (mem_tile.mp hu).1 x
  rcases h with h | h
  · left
    exact block_coord (v:=0) hm hi (by omega) (by simpa [place] using h)
  · right
    have e : p x = w x-1 := by
      apply block_coord (v:=3*(m:ℤ)-1) hm hi (by omega)
      unfold place spread at h
      linarith
    omega

private theorem transfer_contact (hm : 0 < m) (h : Match x w A B) {r : Point ι}
    (hr : r x = 0 ∨ r x+1 = spread m w x) (ha : r ∈ liftMask m A) :
    r ∈ liftMask m B := by
  obtain ⟨p,hp,u,hu,rfl⟩ := mem_lift.mp ha
  exact mem_lift.mpr ⟨p,(h p (coarse_electrode hm hu hr)).mp hp,u,hu,rfl⟩

theorem match_lift (hm : 0 < m) (h : Match x w A B) :
    Match x (spread m w) (liftMask m A) (liftMask m B) := by
  intro r hr
  exact ⟨transfer_contact hm h hr,
    transfer_contact hm (fun p hp => (h p hp).symm) hr⟩

end Diffraction.Routing

