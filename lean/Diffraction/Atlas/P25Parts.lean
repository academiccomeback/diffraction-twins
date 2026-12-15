import Diffraction.Atlas.P25Groups

/-! Decompose matched returns into the identical, centrally inverted
and remaining pairs. The first two classes may intersect, so their
common cardinality is retained explicitly. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Atlas.P25
open Routing Enumeration Enumeration.Manifest Enumeration.Grid

abbrev Pair := Routing.Mask Axis × Routing.Mask Axis

def copies (x : Entry) (k : ℕ) : Set Pair :=
  {p | p ∈ matchedReturns x k ∧ p.1 = p.2}
def reflected (x : Entry) (k : ℕ) : Set Pair :=
  {p | p ∈ matchedReturns x k ∧ inverted (dims x.s) p.1 = p.2}
def sporadic (x : Entry) (k : ℕ) : Set Pair :=
  {p | p ∈ matchedReturns x k ∧ p.1 ≠ p.2 ∧ inverted (dims x.s) p.1 ≠ p.2}

def dup (A : Routing.Mask Axis) : Pair := (A,A)
def turn (s : Shape) (A : Routing.Mask Axis) : Pair := (A,inverted (dims s) A)

variable {x : Entry} {k : ℕ} {A B : Routing.Mask Axis}

theorem matched_finite (x : Entry) (k : ℕ) : (matchedReturns x k).Finite := by
  have f := (box (dims x.s)).powerset.finite_toSet
  apply (f.prod f).subset
  intro p hp
  exact ⟨Finset.mem_powerset.mpr hp.1.insideP,Finset.mem_powerset.mpr hp.1.insideQ⟩

theorem parts (x : Entry) (k : ℕ) :
    (matchedReturns x k).ncard + (copies x k ∩ reflected x k).ncard =
    (copies x k).ncard + (reflected x k).ncard + (sporadic x k).ncard := by
  have union : matchedReturns x k = (copies x k ∪ reflected x k) ∪ sporadic x k := by
    ext p
    simp only [copies,reflected,sporadic,Set.mem_union,Set.mem_ofPred_eq]
    tauto
  have dis : Disjoint (copies x k ∪ reflected x k) (sporadic x k) := by
    apply Set.disjoint_left.mpr
    rintro p (h|h) z
    · exact z.2.1 h.2
    · exact z.2.2 h.2
  have fin := matched_finite x k
  have left : (copies x k).Finite := fin.subset (fun _ h => h.1)
  have right : (reflected x k).Finite := fin.subset (fun _ h => h.1)
  have other : (sporadic x k).Finite := fin.subset (fun _ h => h.1)
  rw [union,Set.ncard_union_eq dis (left.union right) other,add_right_comm,
    Set.ncard_union_add_ncard_inter _ _ left right]

theorem dup_member (v : Verified x) (inside : A ⊆ box (dims x.s))
    (a : distance x.A A ≤ k) (b : distance x.B A ≤ k) :
    dup A ∈ copies x k := by
  have ne : A ≠ x.A ∨ A ≠ x.B := by
    by_contra! e
    exact v.robust.dead ((e.1.symm.trans e.2) ▸ v.robust.live)
  exact ⟨⟨⟨inside,inside,fun _ => rfl,ne,a,b⟩,fun _ _ => Iff.rfl⟩,rfl⟩

theorem copies_eq (v : Verified x) (k : ℕ) :
    copies x k = dup '' masks x.s x.a x.b 0 k k := by
  ext ⟨A,B⟩
  constructor
  · rintro ⟨⟨h,_⟩,e⟩
    change A = B at e
    subst B
    refine ⟨A,⟨h.insideP,?_,h.first,h.second⟩,rfl⟩
    intro p hp
    simp [mem_pixels] at hp
  · rintro ⟨A,⟨inside,_,a,b⟩,eq⟩
    rw [← eq]
    exact dup_member v inside a b

theorem reflected_eq (v : Verified x) (k : ℕ) :
    reflected x k = turn x.s ''
      masks x.s x.a (reverseBits x.s x.b) (boundary x.s) k k := by
  ext ⟨A,B⟩
  constructor
  · rintro ⟨⟨h,contacts⟩,e⟩
    change inverted (dims x.s) A = B at e
    subst B
    refine ⟨A,⟨h.insideP,(tied_ends h.insideP).mpr contacts,h.first,?_⟩,rfl⟩
    rw [reverse_pixels,inv_distance]
    exact h.second
  · rintro ⟨A,⟨inside,sym,a,b⟩,eq⟩
    rw [← eq]
    rw [reverse_pixels,inv_distance] at b
    have ne : A ≠ x.A ∨ inverted (dims x.s) A ≠ x.B := by
      by_contra! e
      have f := e.2
      rw [e.1] at f
      exact v.robust.dead (f ▸ inverted_cross v.robust.live)
    exact ⟨⟨⟨inside,inverted_inside inside,inv_same x.s A,ne,a,b⟩,
      (tied_ends inside).mp sym⟩,rfl⟩

theorem both_eq (v : Verified x) (k : ℕ) :
    copies x k ∩ reflected x k = dup '' masks x.s x.a x.b (board x.s) k k := by
  ext ⟨A,B⟩
  constructor
  · rintro ⟨⟨⟨h,_⟩,e⟩,_,f⟩
    change A = B at e
    subst B
    exact ⟨A,⟨h.insideP,(tied_board h.insideP).mpr f.symm,h.first,h.second⟩,rfl⟩
  · rintro ⟨A,⟨inside,sym,a,b⟩,eq⟩
    rw [← eq]
    have m := dup_member v inside a b
    exact ⟨m,m.1,((tied_board inside).mp sym).symm⟩

theorem dup_inj : Function.Injective dup := fun _ _ e => congrArg Prod.fst e
theorem turn_inj (s : Shape) : Function.Injective (turn s) := fun _ _ e => congrArg Prod.fst e

theorem class_counts (v : Verified x) (k : ℕ) (plain : goodGroups x.s 0 = true)
    (ends : goodGroups x.s (boundary x.s) = true)
    (all : goodGroups x.s (board x.s) = true) :
    (matchedReturns x k).ncard + ways x.s x.a x.b (groups x.s (board x.s)) k k =
    ways x.s x.a x.b (groups x.s 0) k k +
    ways x.s x.a (reverseBits x.s x.b) (groups x.s (boundary x.s)) k k +
    (sporadic x k).ncard := by
  have eq := parts x k
  rw [both_eq v,copies_eq v,reflected_eq v,dup_inj.injOn.ncard_image,dup_inj.injOn.ncard_image,
    (turn_inj x.s).injOn.ncard_image,masks_card all,masks_card plain,masks_card ends] at eq
  exact eq

end Diffraction.Atlas.P25
