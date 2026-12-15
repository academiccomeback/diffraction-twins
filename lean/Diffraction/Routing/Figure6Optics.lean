import Diffraction.Routing.Sharp
import Diffraction.Atlas.Hist
import Diffraction.Atlas.Edges

/-! The exact supports in Figure 6, with geometric claims stated directly
on finite sets of lattice sites and their scaled copies. -/
set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace Diffraction.Routing.Figure6
open Finset

def layout : Enumeration.Manifest.Shape := ⟨7,5,2⟩

theorem routing_ok : Atlas.graphs layout = true := by decide +kernel

theorem robust : Enumeration.Robust 0 dims A B :=
  ⟨positive,inside fa,inside fb,
   (Atlas.power_iff (s:=layout) (m:=fa) (b:=fb) (by decide)).mp (by decide +kernel),
   Atlas.sameEnds_iff (s:=layout) (m:=fa) (b:=fb) |>.mp (by decide +kernel),
   two_paths,needs_two⟩

theorem tight : Enumeration.Joint dims A B :=
  Atlas.joint_ok (s:=layout) (m:=fa) (b:=fb) (by decide +kernel)

/-- Minimum numbers of additions for a planar route in either orientation. -/
theorem planar_distances :
    Atlas.ExactCost layout .xy A 2 ∧ Atlas.ExactCost layout .xz A 2 :=
  ⟨Atlas.exact_cost (m:=fa) (k:=2) (r:=.xy) routing_ok (by decide +kernel)
     (.inr (by decide +kernel)),
   Atlas.exact_cost (m:=fa) (k:=2) (r:=.xz) routing_ok (by decide +kernel)
     (.inr (by decide +kernel))⟩

/-- The edit set may include either electrode. Every crossing in any
submask of the augmented conductor must visit different rows and layers. -/
theorem both_axes {D E : Mask Axis} (he : E ⊆ box dims) (n : E.card ≤ 1)
    (hd : D ⊆ A ∪ E) :
    (∀ z, ¬ Cross 0 Face dims (D.filter (fun p => p 2 = z))) ∧
    (∀ y, ¬ Cross 0 Face dims (D.filter (fun p => p 1 = y))) := by
  constructor
  · intro z h
    exact planar_distances.1.2 1 (by decide)
      ⟨E,he,n,Atlas.enlarge ((Atlas.slice_iff (s:=layout) 2 D).mpr ⟨z,h⟩) hd⟩
  · intro y h
    exact planar_distances.2.2 1 (by decide)
      ⟨E,he,n,Atlas.enlarge ((Atlas.slice_iff (s:=layout) 1 D).mpr ⟨y,h⟩) hd⟩

def toggle (D : Mask Axis) (p : Site) : Mask Axis :=
  if p ∈ D then D.erase p else insert p D

@[simp] theorem mem_toggle {D : Mask Axis} {p q : Site} :
    q ∈ toggle D p ↔ (q ∈ D ∧ q ≠ p) ∨ (q ∉ D ∧ q = p) := by
  by_cases e : q = p
  · subst q
    by_cases h : p ∈ D <;> simp [toggle,h]
  by_cases h : p ∈ D <;> simp [toggle,h,e]

theorem pixels_toggle (b i : ℕ) (hi : i < 70) :
    pixels (b ^^^ (1 <<< i)) = toggle (pixels b) (voxel i) := by
  ext q
  change q ∈ Enumeration.Grid.pixels layout (b ^^^ Atlas.bit i) ↔ _
  rw [Atlas.in_xor,Atlas.pixels_one (s:=layout) (i:=i) hi,mem_toggle,mem_singleton]
  rfl

theorem toggle_sub (D : Mask Axis) (p : Site) : toggle D p ⊆ D ∪ {p} := by
  intro q hq
  exact mem_union.mpr ((mem_toggle.mp hq).imp And.left (fun h => mem_singleton.mpr h.2))

theorem one_edit (p : Site) (hp : p ∈ box dims) :
    Cross 0 Face dims (toggle A p) ∧ ¬ Cross 0 Face dims (toggle B p) ∧
    (∀ z, ¬ Cross 0 Face dims ((toggle A p).filter (fun q => q 2 = z))) ∧
    (∀ y, ¬ Cross 0 Face dims ((toggle A p).filter (fun q => q 1 = y))) := by
  refine ⟨?_,?_,both_axes (singleton_subset_iff.mpr hp) (card_singleton _).le (toggle_sub A p)⟩
  · apply Atlas.enlarge ((Atlas.wire_iff positive robust.insideA).mp two_paths p hp)
    intro q hq
    exact mem_toggle.mpr (.inl (mem_erase.mp hq).symm)
  · intro h
    apply (Atlas.gap_iff positive robust.insideB).mp needs_two p hp
    apply Atlas.enlarge h
    intro q hq
    exact mem_insert.mpr ((mem_toggle.mp hq).elim (fun e => .inr e.1) (fun e => .inl e.2))

/-- The stated circuit pair attains both bounds simultaneously at each scale. -/
theorem lifted {m : ℕ} (hm : 0 < m) :
    TileBounds m 0 dims A B ∧
    wire 0 (spread m dims) (liftMask m A) = 2*m^2 ∧
    gap 0 Corner (spread m dims) (liftMask m B) = 2*m :=
  ⟨theorem7 (by decide) hm positive robust.insideA robust.insideB robust.same robust.contacts,
    sharpness hm⟩

end Diffraction.Routing.Figure6

