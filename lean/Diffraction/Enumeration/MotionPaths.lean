import Diffraction.Enumeration.Motion

/-! Reflection of an electrical path. A horizontal reflection reverses
the traversal, so the last vertex becomes the start. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Enumeration.Motion
open Manifest Grid Routing Finset
open Atlas (Arc Budget NeedsAxes)

variable {s : Shape} {f : Motion s} {A B C D : Routing.Mask Axis}
  {R : Point Axis → Point Axis → Prop} {k : ℕ}

theorem path (f : Motion s)
    (edge : ∀ {p q}, R p q → R (f.act p) (f.act q))
    (rev : ∀ {p q}, R p q → R q p)
    (use : ∀ p ∈ A, f.act p ∈ C)
    (hc : Cross 0 R (dims s) A) : Cross 0 R (dims s) C := by
  obtain ⟨p,hp,exit⟩ := hc
  cases e : f.flip 0
  · refine ⟨f.act p,?_,by simpa [act,f.fixed,Atlas.flipAt,e]⟩
    clear exit
    induction hp with
    | start h left => exact .start (use _ h) (by simp [act,f.fixed,Atlas.flipAt,e,left])
    | next _ hq h ih => exact .next ih (use _ hq) (edge h)
  · have first : Reach 0 R C (f.act p) := by
      refine .start (use _ hp.mem) ?_
      simp only [act,f.fixed,Atlas.flipAt,e,↓reduceIte]
      omega
    clear exit
    induction hp with
    | start h left =>
      exact ⟨_,first,by simp only [act,f.fixed,Atlas.flipAt,e,↓reduceIte];omega⟩
    | next prev _ h ih => exact ih (.next first (use _ prev.mem) (rev (edge h)))

private theorem reverse_face {p q : Point Axis} (h : Face p q) : Face q p := by
  obtain ⟨i,e,rest⟩ := h
  exact ⟨i,e.symm,fun j ne => (rest j ne).symm⟩

private theorem reverse_corner {p q : Point Axis} (h : Corner p q) : Corner q p :=
  ⟨h.1.symm,fun i => (h.2 i).symm⟩

theorem Carries.wire_le (h : f.Carries A C) :
    wire 0 (dims s) A ≤ wire 0 (dims s) C := by
  obtain ⟨E,sub,cost,cut⟩ := wire_spec 0 (dims s) C
  have sub' : E.image f.inv.act ⊆ A := image_subset_iff.mpr fun p hp => h.pull (sub hp)
  have cut' : ¬ Cross 0 Face (dims s) (A \ E.image f.inv.act) := by
    intro live
    apply cut
    refine f.path (fun e => f.face e) (fun e => reverse_face e) ?_ live
    intro p hp
    obtain ⟨old,avoid⟩ := mem_sdiff.mp hp
    exact mem_sdiff.mpr ⟨h.addressed old,fun bad =>
      avoid (mem_image.mpr ⟨_,bad,f.inv_act _⟩)⟩
  exact (Routing.wire_le sub' cut').trans (card_image_le.trans cost.le)

theorem Carries.wire_eq (h : f.Carries A C) :
    wire 0 (dims s) A = wire 0 (dims s) C :=
  le_antisymm h.wire_le h.inv.wire_le

theorem Carries.budget (h : f.Carries A C) {r : Atlas.Rule}
    (edge : ∀ {p q}, Arc r p q → Arc r (f.act p) (f.act q))
    (rev : ∀ {p q}, Arc r p q → Arc r q p)
    (ok : Budget s r A k) : Budget s r C k := by
  obtain ⟨E,sub,n,live⟩ := ok
  refine ⟨E.image f.act,image_subset_iff.mpr (fun p hp => f.box_map (sub hp)),
    card_image_le.trans n,f.path edge rev ?_ live⟩
  intro p hp
  exact mem_union.mpr ((mem_union.mp hp).imp (fun a => h.addressed a) (mem_image_of_mem _))

theorem Carries.gap_eq (h : f.Carries A C) {r : Atlas.Rule}
    (pos : Atlas.positive s = true) (ha : A ⊆ box (dims s)) (hc : C ⊆ box (dims s))
    (edge : ∀ (u : Motion s) {p q}, Arc r p q → Arc r (u.act p) (u.act q))
    (rev : ∀ {p q}, Arc r p q → Arc r q p)
    (step : ∀ {p q}, Face p q → Arc r p q) :
    gap 0 (Arc r) (dims s) A = gap 0 (Arc r) (dims s) C := by
  apply le_antisymm
  · apply (Atlas.budget_gap pos ha step).mp
    apply h.inv.budget (edge _) rev
    exact (Atlas.budget_gap pos hc step).mpr le_rfl
  · apply (Atlas.budget_gap pos hc step).mp
    apply h.budget (edge _) rev
    exact (Atlas.budget_gap pos ha step).mpr le_rfl

theorem Carries.face_gap (h : f.Carries A C)
    (pos : Atlas.positive s = true) (ha : A ⊆ box (dims s)) (hc : C ⊆ box (dims s)) :
    gap 0 Face (dims s) A = gap 0 Face (dims s) C :=
  h.gap_eq (r:=.face) pos ha hc (fun u {_ _} e => u.face e)
    (fun e => reverse_face e) (fun e => e)

theorem Carries.corner_gap (h : f.Carries A C)
    (pos : Atlas.positive s = true) (ha : A ⊆ box (dims s)) (hc : C ⊆ box (dims s)) :
    gap 0 Corner (dims s) A = gap 0 Corner (dims s) C :=
  h.gap_eq (r:=.corner) pos ha hc (fun u {_ _} e => u.corner e)
    (fun e => reverse_corner e) (fun e => face_corner e)

theorem Carries.axes (a : f.Carries A C) (req : NeedsAxes s A k) : NeedsAxes s C k := by
  apply Atlas.allAxes_meaning.mpr
  intro E sub n
  let F := E.image f.inv.act
  have sub' : F ⊆ box (dims s) := image_subset_iff.mpr fun p hp => f.inv.box_map (sub hp)
  have old := Atlas.allAxes_meaning.mp req F sub' (card_image_le.trans n)
  have blocked (j : Axis) (ne : j ≠ 0) (z : ℤ) :
      ¬ Cross 0 Face (dims s) ((C ∪ E).filter (fun q => q j = z)) := by
    intro live
    let i := f.perm j
    let v := Atlas.flipAt (dims s i) (f.inv.flip i) z
    have blocked' : ¬ Cross 0 Face (dims s) ((A ∪ F).filter (fun p => p i = v)) := by
      have hi : i ≠ 0 := fun e => ne (f.perm.injective (e.trans f.fixed.symm))
      rcases Grid.axes i with e | e | e
      · exact (hi e).elim
      · rw [e]; exact old.2 v
      · rw [e]; exact old.1 v
    apply blocked'
    refine f.inv.path (fun e => f.inv.face e) (fun e => reverse_face e) ?_ live
    intro p hp
    obtain ⟨occ,lock⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨mem_union.mpr ((mem_union.mp occ).imp
      (fun h => a.pull h) (mem_image_of_mem _)),?_⟩
    simp only [act,Motion.inv,v,i,Equiv.symm_apply_apply,lock]
  exact ⟨blocked 2 (by decide),blocked 1 (by decide)⟩

theorem Carries.axes_iff (a : f.Carries A C) :
    NeedsAxes s A k ↔ NeedsAxes s C k := ⟨a.axes,a.inv.axes⟩

end Diffraction.Enumeration.Motion

