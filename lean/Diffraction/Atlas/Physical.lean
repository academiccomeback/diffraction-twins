import Diffraction.Atlas.Nearby
import Diffraction.Recovery.Crossing

set_option autoImplicit false
noncomputable section
namespace Diffraction.Atlas
open Finset Routing

open Enumeration Enumeration.Manifest Enumeration.Grid


/-! Relate the two threshold tests to arbitrary edits and all-frequency
power, using the same finite coordinate masks as the enumeration.
An edit at either electrode is allowed. -/

open Recovery (sites power)

variable {w : Point Axis} {A B P Q : Routing.Mask Axis} {k : ℕ}
  {s : Shape} {x : Entry}

theorem wire_mixed (a : A ⊆ box w) :
    k < wire 0 w A ↔
      ∀ P ⊆ box w, distance A P ≤ k → Cross 0 Face w P := by
  constructor
  · intro lt P _ small
    have n := (card_le_card (subset_union_left (s₁:=A \ P) (s₂:=P \ A))).trans small
    have cross : Cross 0 Face w (A \ (A \ P)) := by
      by_contra no
      exact lt.not_ge ((wire_le sdiff_subset no).trans n)
    obtain ⟨p,hp,e⟩ := cross
    refine ⟨p,hp.mono ?_,e⟩
    intro y hy
    simp only [mem_sdiff] at hy
    tauto
  intro keep
  by_contra! high
  obtain ⟨E,sub,eq,no⟩ := wire_spec 0 w A
  have cost : distance A (A \ E) ≤ k := by
    apply le_trans _ (eq.le.trans high)
    apply card_le_card
    intro p h
    simp only [mem_union,mem_sdiff] at h
    tauto
  exact no (keep _ (sdiff_subset.trans a) cost)

theorem gap_mixed (pos : ∀ i, 0 < w i) (b : B ⊆ box w) :
    k < gap 0 Face w B ↔
      ∀ Q ⊆ box w, distance B Q ≤ k → ¬ Cross 0 Face w Q := by
  constructor
  · rintro lt Q q small ⟨p,hp,e⟩
    have c : ConnectedWith 0 Face w (free Axis) B (Q \ B).card := by
      rw [ConnectedWith,scope_free,inter_eq_left.mpr b]
      refine ⟨_,sdiff_subset_sdiff q (Subset.refl _),rfl,p,hp.mono ?_,e⟩
      intro y hy
      simp only [mem_union,mem_sdiff];tauto
    exact lt.not_ge (c.lower.trans ((card_le_card subset_union_right).trans small))
  intro keep
  by_contra! high
  have v : Valid 0 w (free Axis) := ⟨pos,rfl,by simp [free]⟩
  have good := gapIn_spec (step:=Face) v B (fun t => t)
  rw [ConnectedWith,scope_free,inter_eq_left.mpr b] at good
  obtain ⟨E,sub,eq,t⟩ := good
  have cost : distance B (B ∪ E) ≤ k := by
    apply le_trans _ (eq.le.trans high)
    apply card_le_card
    intro p hp
    simp only [mem_union,mem_sdiff] at hp
    tauto
  exact keep _ (union_subset b (sub.trans sdiff_subset)) cost t

theorem robust_iff (pos : ∀ i, 0 < w i) (a : A ⊆ box w) (b : B ⊆ box w) :
    Robust 0 w A B ↔
    (∀ u, power (sites A) u = power (sites B) u) ∧ Match 0 w A B ∧
      (∀ P ⊆ box w, distance A P ≤ 1 → Cross 0 Face w P) ∧
      (∀ Q ⊆ box w, distance B Q ≤ 1 → ¬ Cross 0 Face w Q) := by
  rw [Recovery.sites_power_iff,← wire_mixed a,← gap_mixed pos b]
  exact ⟨fun h => ⟨h.same,h.contacts,h.wireBound,h.gapBound⟩,
    fun ⟨u,v,y,z⟩ => ⟨pos,a,b,u,v,y,z⟩⟩

theorem optical_iff :
    Optical x k P Q ↔ P ⊆ box (dims x.s) ∧ Q ⊆ box (dims x.s) ∧
    (∀ u, power (sites P) u = power (sites Q) u) ∧ (P ≠ x.A ∨ Q ≠ x.B) ∧
    max (distance x.A P) (distance x.B Q) ≤ k := by
  rw [Recovery.sites_power_iff,max_le_iff]
  exact ⟨fun h => ⟨h.insideP,h.insideQ,h.same,h.changed,h.first,h.second⟩,
    fun ⟨a,b,c,d,e,f⟩ => ⟨a,b,c,d,e,f⟩⟩

end Diffraction.Atlas
