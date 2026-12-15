import Diffraction.Enumeration.MotionPaths
import Diffraction.Enumeration.Lower

/-! Soundness of every oriented pair in the atlas. A presentation of a
pair by an entry transports the verified statistics of that entry. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Enumeration
open Manifest Grid Routing Finset
open Atlas (NeedsAxes Presents Entry)

variable {s : Shape} {A B C D : Routing.Mask Axis} {g : ℕ} {x : Entry}

namespace Motion

theorem realizes (hg : g < Atlas.sym s) : ∃ f : Motion s, f.act = Atlas.transform s g := by
  by_cases swap : g.testBit 3 = true
  · have equal : s.height = s.depth := by
      by_contra ne
      rw [Atlas.sym,if_neg ne] at hg
      rw [Nat.testBit_lt_two_pow (show g < 2^3 from hg)] at swap
      contradiction
    have sz (i : Axis) : dims s (Equiv.swap (1:Axis) 2 i) = dims s i := by
      rcases Grid.axes i with rfl|rfl|rfl <;>
        simp [dims,equal,show Equiv.swap (1:Axis) 2 0 = 0 by decide]
    refine ⟨⟨Equiv.swap 1 2,fun i => if i = 0 then g.testBit 2 else
      if i = 1 then g.testBit 0 else g.testBit 1,by decide,sz⟩,?_⟩
    funext p i
    rcases Grid.axes i with rfl|rfl|rfl <;>
      simp [act,Atlas.transform,swap,equal,dims,show Equiv.swap (1:Axis) 2 0 = 0 by decide]
  · refine ⟨⟨Equiv.refl _,fun i => g.testBit (2-i.val),rfl,fun _ => rfl⟩,?_⟩
    funext p i
    rcases Grid.axes i with rfl|rfl|rfl <;> rw [Atlas.transform,if_neg swap] <;> rfl

theorem presentation (e : Presents s A B x) (ha : A ⊆ box (dims s)) (hb : B ⊆ box (dims s)) :
    ∃ f : Motion s, f.Carries A x.A ∧ f.Carries B x.B := by
  obtain ⟨hx,rfl,g,hg,pair⟩ := e
  obtain ⟨f,eq⟩ := realizes hg
  have v := Atlas.all_verified hx
  have full (p : Point Axis) :
      (p ∈ A ↔ f.act p ∈ x.A) ∧ (p ∈ B ↔ f.act p ∈ x.B) := by
    by_cases hp : p ∈ box (dims x.s)
    · rw [eq]
      exact pair p hp
    have outside : f.act p ∉ box (dims x.s) := by
      intro h
      exact hp (by simpa only [inv_act] using f.inv.box_map h)
    exact ⟨iff_of_false (fun h => hp (ha h)) (fun h => outside (v.robust.insideA h)),
      iff_of_false (fun h => hp (hb h)) (fun h => outside (v.robust.insideB h))⟩
  exact ⟨f,fun p => (full p).1,fun p => (full p).2⟩

variable {f : Motion s}

theorem Carries.card (h : f.Carries A C) : A.card = C.card :=
  card_bij' (fun p _ => f.act p) (fun p _ => f.inv.act p)
    (fun _ hp => h.addressed hp) (fun _ hp => h.pull hp)
    (fun p _ => f.inv_act p) (fun p _ => f.act_inv p)

theorem Carries.minus (a : f.Carries A C) (b : f.Carries B D) :
    f.Carries (A \ B) (C \ D) := by
  intro p
  rw [mem_sdiff,mem_sdiff,a p,b p]

theorem Carries.lags (a : f.Carries A C) : (Atlas.lags A).card = (Atlas.lags C).card := by
  apply card_bij (fun d _ => f.delta d)
  · intro d hd
    rwa [← Atlas.nonzero_iff,← a.histogram,Atlas.nonzero_iff]
  · exact fun _ _ _ _ e => f.delta_injective e
  · intro d hd
    obtain ⟨⟨p,q⟩,z,rfl⟩ := mem_image.mp hd
    obtain ⟨hp,hq⟩ := mem_product.mp z
    refine ⟨f.inv.act p - f.inv.act q,mem_image.mpr
      ⟨(_, _),mem_product.mpr ⟨a.pull hp,a.pull hq⟩,rfl⟩,?_⟩
    rw [difference,act_inv,act_inv]

theorem Carries.corner_cross (a : f.Carries A C) :
    Cross 0 Corner (dims s) A ↔ Cross 0 Corner (dims s) C := by
  have rev {p q : Point Axis} (h : Corner p q) : Corner q p :=
    ⟨h.1.symm,fun i => (h.2 i).symm⟩
  exact ⟨f.path (fun e => f.corner e) (fun e => rev e) (fun _ hp => a.addressed hp),
    f.inv.path (fun e => f.inv.corner e) (fun e => rev e) (fun _ hp => a.pull hp)⟩

end Motion

structure Orientation (s : Shape) (A B : Routing.Mask Axis) (x : Entry) : Prop where
  robust : Robust 0 (dims s) A B
  joint : Joint (dims s) A B
  populationA : A.card = x.sites
  populationB : B.card = x.sites
  different : ((A \ B) ∪ (B \ A)).card = x.changes
  lags : (Atlas.lags A).card = x.lags
  wireEq : wire 0 (dims s) A = 2
  gapEq : gap 0 Face (dims s) B = 2
  axes : ∀ k, NeedsAxes s A k ↔ k < x.xy ∧ k < x.xz
  diagonal : x.corners = true ↔ Cross 0 Corner (dims s) B
  diagonalSafe : x.cornerSafe = true ↔ 2 ≤ gap 0 Corner (dims s) B

theorem orientation (e : Presents s A B x) (ha : A ⊆ box (dims s)) (hb : B ⊆ box (dims s)) :
    Orientation s A B x := by
  obtain ⟨f,a,b⟩ := Motion.presentation e ha hb
  obtain ⟨hx,rfl,-⟩ := e
  have v := Atlas.all_verified hx
  have pos := Atlas.positive_shape (Atlas.has_shape hx)
  have wireEq := a.wire_eq.trans v.wireEq
  have gapEq := (b.face_gap pos hb v.robust.insideB).trans v.gapEq
  refine ⟨⟨v.robust.positive,ha,hb,a.inv.same b.inv v.robust.same,
    a.inv.contacts b.inv v.robust.contacts,wireEq.ge,gapEq.ge⟩,
    a.inv.joint b.inv v.joint,a.card.trans v.populationA,b.card.trans v.populationB,
    ((a.minus b).union (b.minus a)).card.trans v.different,a.lags.trans v.occupiedLags,
    wireEq,gapEq,fun _ => a.axes_iff.trans (Atlas.criteria hx),
    v.diagonal.trans b.corner_cross.symm,?_⟩
  rw [b.corner_gap pos hb v.robust.insideB]
  exact v.diagonalSafe

theorem Exhaustive.classification_iff (cert : Exhaustive)
    (ha : A ⊆ box (dims s)) (hb : B ⊆ box (dims s)) (sort : s.depth ≤ s.height)
    (small : s.volume ≤ if s.depth = 1 then 55 else 72) :
    (Robust 0 (dims s) A B ∧ Joint (dims s) A B) ↔ ∃! x, Presents s A B x := by
  constructor
  · exact fun e => cert.classified e.1 e.2 sort small
  rintro ⟨x,e,-⟩
  have v := orientation e ha hb
  exact ⟨v.robust,v.joint⟩

end Diffraction.Enumeration

