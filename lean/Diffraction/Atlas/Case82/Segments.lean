import Diffraction.Atlas.Case82.Search

/-!
# Splitting large checks into bounded pieces

For each round, adjacent ranges of groups may be checked independently.
A round can also discharge one child separately. The skip identity below
requires a proof for that exact child.
-/

set_option autoImplicit false
namespace Diffraction.Atlas.Case82

def groups (r : Round) (db : Cache) (n : ℕ) : Bool :=
  usingSheet db r.c r.w r.i fun l =>
    usingSheet db r.d r.v r.j fun _ => decide (l.length ≤ n)

def sectionOK (r : Round) (db : Cache) (p : Duo → Duo → Bool) (i n : ℕ) : Bool :=
  let l := (db r.c r.w r.i).groups
  let s := (db r.d r.v r.j).groups
  query ((l.drop i).take n) s r.first r.second p

variable {r : Round} {db : Cache} {p : Duo → Duo → Bool} {i n m : ℕ}

theorem joinSections (a : sectionOK r db p i n) (b : sectionOK r db p (i+n) m) :
    sectionOK r db p i (n+m) := by
  simp only [sectionOK,query,List.take_add,List.drop_drop,List.all_append,Bool.and_eq_true] at *
  exact ⟨a,b⟩

theorem checked (h : groups r db n) (hs : sectionOK r db p 0 n) : r.check db p := by
  simp only [groups,usingSheet,Round.check,against,sectionOK,List.drop_zero] at *
  split at h
  next hu =>
    rw [if_pos hu]
    split at h
    next hv =>
      rw [if_pos hv]
      rwa [List.take_of_length_le (of_decide_eq_true h)] at hs
    contradiction
  contradiction

def skip (p : Duo → Duo → Bool) (a b : Duo) : Duo → Duo → Bool :=
  fun x y => if x=a ∧ y=b then true else p x y

theorem separate {a b : Duo} (hx : p a b) (he : r.check db (skip p a b)) : r.check db p := by
  have e : skip p a b = p := by
    funext x y
    unfold skip
    split
    · next h => rw [h.1,h.2,hx]
    rfl
  rwa [e] at he

end Diffraction.Atlas.Case82

