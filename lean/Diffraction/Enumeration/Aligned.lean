import Diffraction.Enumeration.Sorting
import Diffraction.Enumeration.Thresholds

/-! The area-55 affirmative example in each simultaneous orientation.
This makes the direct-sum minimum a full classification. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Enumeration
open Manifest Grid Routing
open Direct (Aligned marks reflected reposition)

def offset55 (a b : Bool) : Direct.Site := (if a then 4 else 0,if b then 10 else 0)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem orientations55 :
    ∀ z ∈ Atlas.atlas ⟨5,11,1⟩, ∃ a b : Bool,
      ((marks 5 11 sa).map (reposition (reflected a b) (offset55 a b))).Perm (marks 5 11 z.1) ∧
      ((marks 5 11 sb).map (reposition (reflected a b) (offset55 a b))).Perm (marks 5 11 z.2) := by
  decide +kernel

theorem aligned55 {a b : ℕ} (h : (a,b) ∈ Atlas.atlas ⟨5,11,1⟩) :
    Aligned (Direct.image 5 11 a) (Direct.image 5 11 b) := by
  obtain ⟨x,y,left,right⟩ := orientations55 _ h
  exact Direct.reorient (Direct.reflected_injective x y) _ left right Direct.slim_aligned

variable {s : Shape} {A B : Routing.Mask Axis}

theorem aligned_entry (h : Robust 0 (dims s) A B) (p : Represented s A B (Atlas.get 2)) :
    AlignedPlanar s A B := by
  have r := order_robust h
  have eq : orderedShape s = ⟨5,11,1⟩ := p.2.1.symm
  have flat : (orderedShape s).depth = 1 := by rw [eq]
  have member : (encode (orderedShape s) (orderedMask s A),
      encode (orderedShape s) (orderedMask s B)) ∈ Atlas.atlas (orderedShape s) :=
    (Atlas.equivalent (Atlas.all_sorted _)).mpr
      ⟨_,(Atlas.presents_iff r.insideA r.insideB).mp p⟩
  refine ⟨flat,?_⟩
  rw [← image_code r.insideA flat,← image_code r.insideB flat]
  rw [eq] at member ⊢
  exact aligned55 member

theorem Exhaustive.aligned_iff (cert : Exhaustive)
    (h : Robust 0 (dims s) A B) (plane : Planar s) (small : s.volume ≤ 55) :
    AlignedPlanar s A B ↔ s.volume = 55 := by
  refine ⟨fun e => le_antisymm small (cert.aligned_lower h e),?_⟩
  intro vol
  rcases cert.planar_classes h plane small with ⟨eq,_⟩|⟨_,p⟩
  · have e : s.volume = 54 := (volume_order s).symm.trans (congrArg Shape.volume eq)
    omega
  · exact aligned_entry h p

end Diffraction.Enumeration

