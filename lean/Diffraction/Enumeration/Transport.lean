import Diffraction.Atlas.Bounds

/-! Pull a path and a set of additional sites from a subbox back into
the original box. The coordinate change may exchange y and z. Crucially,
the entire smaller box maps into the original, including new contacts. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Enumeration
open Manifest Grid Finset Routing
open Atlas (Arc Budget NeedsAxes)

structure Subbox (s t : Shape) (σ : Equiv.Perm Axis) (a : Point Axis) : Prop where
  fixed : σ 0 = 0
  left : a 0 = 0
  width : t.width = s.width
  inside : ∀ p ∈ box (dims t), (reframe σ a).symm p ∈ box (dims s)

variable {s t : Shape} {σ : Equiv.Perm Axis} {a : Point Axis}
  {A B : Routing.Mask Axis} {k : ℕ}

namespace Subbox

variable (h : Subbox s t σ a)
include h

theorem budget {r r' : Atlas.Rule}
    (map : ∀ {p q}, Arc r p q → Arc r' ((reframe σ a).symm p) ((reframe σ a).symm q))
    (ok : Budget t r (A.image (reframe σ a)) k) : Budget s r' A k := by
  obtain ⟨E,sub,n,p,path,exit⟩ := ok
  let f := reframe σ a
  have inv (p : Point Axis) : f.symm p 0 = p 0 := by
    simp [f,reframe_inv,h.left,show σ.symm 0 = 0 from σ.symm_apply_eq.mpr h.fixed.symm]
  refine ⟨E.image f.symm,image_subset_iff.mpr (fun p hp => h.inside p (sub hp)),
    card_image_le.trans n,f.symm p,?_,?_⟩
  · have mem {q : Point Axis} (hq : q ∈ A.image f ∪ E) : f.symm q ∈ A ∪ E.image f.symm := by
      rcases mem_union.mp hq with hq|hq
      · obtain ⟨v,hv,rfl⟩ := mem_image.mp hq
        rw [Equiv.symm_apply_apply]
        exact mem_union_left _ hv
      exact mem_union_right _ (mem_image_of_mem _ hq)
    clear exit
    induction path with
    | start hp start => exact .start (mem hp) ((inv _).trans start)
    | next _ hq e ih => exact .next ih (mem hq) (map e)
  · rw [inv,exit,dims,xyz_x,dims,xyz_x,h.width]

theorem axes (old : NeedsAxes s A k) : NeedsAxes t (A.image (reframe σ a)) k := by
  have face {p q} (adj : Face p q) : Face ((reframe σ a).symm p) ((reframe σ a).symm q) := by
    apply (reframe_face σ a).mp
    simpa
  have agree {p q : Point Axis} {i j : Axis} (e : σ i = j) (c : p i = q i) :
      (reframe σ a).symm p j = (reframe σ a).symm q j := by
    subst j
    simp [reframe_inv,c]
  have ne {i : Axis} (hi : i ≠ 0) : σ i ≠ 0 := fun e => hi (σ.injective (e.trans h.fixed.symm))
  constructor
  · intro ok
    rcases Grid.axes (σ 2) with e|e|e
    · exact ne (by decide : (2 : Axis) ≠ 0) e
    · exact old.2 (h.budget (r:=.xy) (r':=.xz) (fun adj => ⟨face adj.1,agree e adj.2⟩) ok)
    · exact old.1 (h.budget (r:=.xy) (r':=.xy) (fun adj => ⟨face adj.1,agree e adj.2⟩) ok)
  · intro ok
    rcases Grid.axes (σ 1) with e|e|e
    · exact ne (by decide : (1 : Axis) ≠ 0) e
    · exact old.2 (h.budget (r:=.xz) (r':=.xz) (fun adj => ⟨face adj.1,agree e adj.2⟩) ok)
    · exact old.1 (h.budget (r:=.xz) (r':=.xy) (fun adj => ⟨face adj.1,agree e adj.2⟩) ok)

theorem corner (old : Robust 0 (dims s) A B)
    (new : Robust 0 (dims t) (A.image (reframe σ a)) (B.image (reframe σ a))) :
    gap 0 Corner (dims s) B ≤ gap 0 Corner (dims t) (B.image (reframe σ a)) := by
  have map {p q} (adj : Corner p q) : Corner ((reframe σ a).symm p) ((reframe σ a).symm q) := by
    refine ⟨(reframe σ a).symm.injective.ne adj.1,fun i => ?_⟩
    have := adj.2 (σ.symm i)
    rw [reframe_inv,reframe_inv]
    omega
  have pos {u : Shape} (e : ∀ i, 0 < dims u i) : Atlas.positive u = true := by
    have := e 0
    have := e 1
    have := e 2
    rw [Atlas.positive,decide_eq_true_eq]
    simp only [dims,xyz_x,xyz_y,xyz_z] at *
    omega
  apply (Atlas.budget_gap (r:=.corner) (pos old.positive) old.insideB
    (fun h => face_corner h)).mp
  apply h.budget (r:=.corner) (r':=.corner) (fun e => map e)
  exact (Atlas.budget_gap (r:=.corner) (pos new.positive) new.insideB
    (fun h => face_corner h)).mpr le_rfl

end Subbox

def order (s : Shape) : Equiv.Perm Axis :=
  if s.depth ≤ s.height then Equiv.refl _ else Equiv.swap 1 2

def orderedShape (s : Shape) : Shape := ⟨s.width,max s.height s.depth,min s.height s.depth⟩

def orderedMask (s : Shape) (A : Routing.Mask Axis) :=
  A.image (reframe (order s) 0)

theorem order_fixed (s : Shape) : order s 0 = 0 := by
  rw [order]; split <;> decide

theorem dims_order (s : Shape) : dims (orderedShape s) = dims s ∘ order s := by
  funext i
  by_cases e : s.depth ≤ s.height
  · simp only [order,e,↓reduceIte,Equiv.refl_apply,Function.comp_apply,orderedShape,
      max_eq_left e,min_eq_right e]
  have le := le_of_not_ge e
  rcases Grid.axes i with rfl|rfl|rfl <;>
    simp [order,e,orderedShape,max_eq_right le,min_eq_left le,dims,
      show Equiv.swap (1:Axis) 2 0 = 0 by decide]

@[simp] theorem volume_order (s : Shape) : (orderedShape s).volume = s.volume := by
  unfold orderedShape Shape.volume
  dsimp
  rcases le_total s.depth s.height with e|e
  · rw [max_eq_left e,min_eq_right e]
  · rw [max_eq_right e,min_eq_left e,mul_right_comm]

@[simp] theorem orderedShape_eq (e : s.depth ≤ s.height) : orderedShape s = s := by
  simp [orderedShape,max_eq_left e,min_eq_right e]

theorem orderedMask_eq (e : s.depth ≤ s.height) (A : Routing.Mask Axis) :
    orderedMask s A = A := by
  have id' : (reframe (order s) 0 : Point Axis → Point Axis) = id := by
    funext p i
    simp [reframe_apply,order,e]
  rw [orderedMask,id',image_id]

theorem subbox_order (s : Shape) : Subbox s (orderedShape s) (order s) 0 := by
  refine ⟨order_fixed s,rfl,rfl,?_⟩
  intro p hp
  rw [dims_order] at hp
  apply mem_box.mpr
  intro i
  simpa [reframe_inv] using mem_box.mp hp ((order s).symm i)

theorem robust_order (h : Robust 0 (dims s) A B) (tight : Joint (dims s) A B) :
    Robust 0 (dims (orderedShape s)) (orderedMask s A) (orderedMask s B) ∧
    Joint (dims (orderedShape s)) (orderedMask s A) (orderedMask s B) := by
  rw [dims_order]
  exact h.permute tight (order_fixed s)

end Diffraction.Enumeration

