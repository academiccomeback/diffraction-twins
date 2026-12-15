import Diffraction.Enumeration.Aligned

/-! Classify all minimizers. The indices are the public, one-based IDs.
The four spatial classes of volume 60 are IDs 3 through 6. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Enumeration
open Manifest Grid Routing
open Atlas (NeedsAxes Entry)

variable {s : Shape} {A B : Routing.Mask Axis}

structure Ties (s : Shape) (A B : Routing.Mask Axis) : Prop where
  plane : (Planar s ∧ s.volume = 54) ↔ Represented s A B (Atlas.get 1)
  aligned : (AlignedPlanar s A B ∧ s.volume = 55) ↔ Represented s A B (Atlas.get 2)
  spatial : (Spatial s ∧ s.volume = 60) ↔
    ∃ i, 3 ≤ i ∧ i ≤ 6 ∧ Represented s A B (Atlas.get i)
  pristine : (Spatial s ∧ NeedsAxes s A 0 ∧ s.volume = 64) ↔ Represented s A B (Atlas.get 11)
  edited : (Spatial s ∧ NeedsAxes s A 1 ∧ s.volume = 70) ↔ Represented s A B (Atlas.get 76)
  corners : (Spatial s ∧ 2 ≤ gap 0 Corner (dims s) B ∧ s.volume = 72) ↔
    Represented s A B (Atlas.get 144)

private def labels (x : Entry) := decide (
    ((x.s.depth = 1 ∧ x.s.volume = 54) ↔ x.id = 1) ∧
    ((x.s.depth = 1 ∧ x.s.volume = 55) ↔ x.id = 2) ∧
    ((2 ≤ x.s.depth ∧ x.s.volume = 60) ↔ 3 ≤ x.id ∧ x.id ≤ 6) ∧
    ((2 ≤ x.s.depth ∧ (0 < x.xy ∧ 0 < x.xz) ∧ x.s.volume = 64) ↔ x.id = 11) ∧
    ((2 ≤ x.s.depth ∧ (1 < x.xy ∧ 1 < x.xz) ∧ x.s.volume = 70) ↔ x.id = 76) ∧
    ((2 ≤ x.s.depth ∧ x.cornerSafe = true ∧ x.s.volume = 72) ↔ x.id = 144))

set_option maxRecDepth 16384
private theorem all_labels : Atlas.entries.all labels = true := by decide +kernel

theorem representative_labels {x : Entry} (h : Robust 0 (dims s) A B)
    (e : Represented s A B x) :
    ((Planar s ∧ s.volume = 54) ↔ x.id = 1) ∧
    ((Planar s ∧ s.volume = 55) ↔ x.id = 2) ∧
    ((Spatial s ∧ s.volume = 60) ↔ 3 ≤ x.id ∧ x.id ≤ 6) ∧
    ((Spatial s ∧ NeedsAxes s A 0 ∧ s.volume = 64) ↔ x.id = 11) ∧
    ((Spatial s ∧ NeedsAxes s A 1 ∧ s.volume = 70) ↔ x.id = 76) ∧
    ((Spatial s ∧ 2 ≤ gap 0 Corner (dims s) B ∧ s.volume = 72) ↔ x.id = 144) := by
  have v := orientation e (ordered_inside h.insideA) (ordered_inside h.insideB)
  have t := List.all_eq_true.mp all_labels x e.1
  rw [labels,decide_eq_true_eq] at t
  simp only [← v.axes 0,← v.axes 1,← order_axes,v.diagonalSafe,← order_corner h,e.2.1,
    volume_order] at t
  exact t

namespace Exhaustive
variable (cert : Exhaustive) (h : Robust 0 (dims s) A B)
include cert h

private theorem by_label (P : Prop) (j : ℕ) (lo : 1 ≤ j) (hi : j ≤ 262)
    (bounds : P → Joint (dims s) A B ∧ s.volume ≤ if min s.height s.depth = 1 then 55 else 72)
    (test : ∀ x, Represented s A B x → (P ↔ x.id = j)) : P ↔ Represented s A B (Atlas.get j) := by
  constructor
  · intro p
    obtain ⟨joint,small⟩ := bounds p
    obtain ⟨x,e,-⟩ := (cert.represented_iff h.insideA h.insideB small).mp ⟨h,joint⟩
    rw [← Atlas.of_id e.1 ((test x e).mp p) lo hi]
    exact e
  exact fun e => (test _ e).mpr (Atlas.id_at _ lo hi)

theorem ties : Ties s A B := by
  have t := cert.lower_bounds h
  have high (sp : Spatial s) (n : s.volume ≤ 72) :
      s.volume ≤ if min s.height s.depth = 1 then 55 else 72 := by
    unfold Spatial at sp
    split <;> omega
  constructor
  · refine cert.by_label h _ _ (by decide) (by decide) ?_
      (fun _ e => (representative_labels h e).1)
    rintro ⟨p,n⟩
    exact ⟨(t.planar p).2 (by omega),by split <;> omega⟩
  · refine cert.by_label h _ _ (by decide) (by decide) ?_ ?_
    · rintro ⟨p,n⟩
      exact ⟨(t.planar p.1).2 n.le,by split <;> omega⟩
    intro x e
    rw [← (representative_labels h e).2.1]
    exact ⟨fun b => ⟨b.1.1,b.2⟩,fun b =>
      ⟨(cert.aligned_iff h b.1 b.2.le).mpr b.2,b.2⟩⟩
  · constructor
    · rintro ⟨p,n⟩
      have j := (t.spatial p).2 n.le
      obtain ⟨x,e,-⟩ := (cert.represented_iff h.insideA h.insideB
        (high p (by omega))).mp ⟨h,j⟩
      obtain ⟨lo,hi⟩ := (representative_labels h e).2.2.1.mp ⟨p,n⟩
      exact ⟨x.id,lo,hi,by rw [← Atlas.of_id e.1 rfl (by omega) (by omega)]; exact e⟩
    rintro ⟨i,lo,hi,e⟩
    apply (representative_labels h e).2.2.1.mpr
    rw [Atlas.id_at i (by omega) (by omega)]
    exact ⟨lo,hi⟩
  · refine cert.by_label h _ _ (by decide) (by decide) ?_
      (fun _ e => (representative_labels h e).2.2.2.1)
    rintro ⟨p,a,n⟩
    exact ⟨(t.pristine p a).2 n.le,high p (by omega)⟩
  · refine cert.by_label h _ _ (by decide) (by decide) ?_
      (fun _ e => (representative_labels h e).2.2.2.2.1)
    rintro ⟨p,a,n⟩
    exact ⟨(t.edited p a).2 n.le,high p (by omega)⟩
  · refine cert.by_label h _ _ (by decide) (by decide) ?_
      (fun _ e => (representative_labels h e).2.2.2.2.2)
    rintro ⟨p,a,n⟩
    exact ⟨(t.corners p a).2 n.le,high p n.le⟩

end Exhaustive
end Diffraction.Enumeration

