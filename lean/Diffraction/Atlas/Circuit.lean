import Diffraction.Atlas.Physical

set_option autoImplicit false
noncomputable section
namespace Diffraction.Atlas
open Finset Routing

open Enumeration Enumeration.Manifest Enumeration.Grid


/-! Translating the additional three-dimensional requirements into
statements about arbitrary edits in the original box. -/

variable {s : Shape} {A B : Routing.Mask Axis} {k : ℕ} {r : Rule}

theorem budget_mixed (a : A ⊆ box (dims s)) :
    Budget s r A k ↔
    ∃ P ⊆ box (dims s), distance A P ≤ k ∧ Cross 0 (Arc r) (dims s) P := by
  constructor
  · rintro ⟨E,h,c,t⟩
    refine ⟨A ∪ E,union_subset a h,le_trans (card_le_card ?_) c,t⟩
    intro p hp
    simp only [mem_union,mem_sdiff] at hp
    tauto
  rintro ⟨P,h,c,t⟩
  refine ⟨P \ A,sdiff_subset.trans h,(card_le_card subset_union_right).trans c,enlarge t ?_⟩
  intro p hp
  simp only [mem_union,mem_sdiff]
  tauto

theorem axes_mixed (a : A ⊆ box (dims s)) :
    NeedsAxes s A k ↔ ∀ P ⊆ box (dims s), distance A P ≤ k →
      (∀ z, ¬ Cross 0 Face (dims s) (P.filter fun q => q 2 = z)) ∧
      (∀ y, ¬ Cross 0 Face (dims s) (P.filter fun q => q 1 = y)) := by
  rw [NeedsAxes,budget_mixed a,budget_mixed a]
  constructor
  · rintro ⟨u,v⟩ P h d
    exact ⟨fun z q => u ⟨P,h,d,(slice_iff 2 P).mpr ⟨z,q⟩⟩,
      fun y q => v ⟨P,h,d,(slice_iff 1 P).mpr ⟨y,q⟩⟩⟩
  intro h
  constructor
  · rintro ⟨P,u,d,t⟩
    obtain ⟨z,q⟩ := (slice_iff (s:=s) 2 P).mp t
    exact (h _ u d).1 z q
  rintro ⟨P,u,d,t⟩
  obtain ⟨y,q⟩ := (slice_iff (s:=s) 1 P).mp t
  exact (h _ u d).2 y q

theorem corner_mixed (pos : positive s = true) (b : B ⊆ box (dims s)) :
    k < gap 0 Corner (dims s) B ↔
      ∀ Q ⊆ box (dims s), distance B Q ≤ k → ¬ Cross 0 Corner (dims s) Q := by
  have e := (budget_gap (r:=.corner) (k:=k) pos b (fun h => face_corner h)).symm.trans
    (budget_mixed b)
  rw [← not_le]
  exact not_congr e |>.trans (by push Not; rfl)

theorem figure6_mixed : let s : Shape := ⟨7,5,2⟩
    ∀ P ⊆ box (dims s), distance (pixels s fa) P ≤ 1 →
      Cross 0 Face (dims s) P ∧
      (∀ z, ¬ Cross 0 Face (dims s) (P.filter fun q => q 2 = z)) ∧
      (∀ y, ¬ Cross 0 Face (dims s) (P.filter fun q => q 1 = y)) := by
  intro s P h m
  have a := volume70.1
  exact ⟨(wire_mixed a.insideA).mp (show 1 < _ from a.wireBound) P h m,
    (axes_mixed a.insideA).mp axes70 P h m⟩

theorem corner_example : let s : Shape := ⟨6,6,2⟩
    ∀ Q ⊆ box (dims s), distance (pixels s cb) Q ≤ 1 → ¬ Cross 0 Corner (dims s) Q :=
  (corner_mixed (s:=⟨6,6,2⟩) (k:=1) (by decide) (inside _ _)).mp corners72

end Diffraction.Atlas
