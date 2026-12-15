import Diffraction.Atlas.Case82.Segments

/-!
# Dividing a group with many continuations

A single equality at an outer lag can leave many possible next columns.
If one of the groups is too large for a single proof, partition its
continuations by a numerical index. The index need not be injective. Its
sole purpose is to cover all equalities by a union of intervals.
-/

set_option autoImplicit false
namespace Diffraction.Atlas.Case82

private theorem mergeSweep {p q h : ℕ → Bool} {n w : ℕ}
    (a : sweep p n w) (b : sweep q n w)
    (combine : ∀ i,p i → q i → h i) : sweep h n w := by
  induction n generalizing w with
  | zero => exact a
  | succ n ih =>
    rw [sweep] at a b ⊢
    by_cases hw : (w == 0) = true
    · exact if_pos hw
    simp only [if_neg hw,Bool.and_eq_true] at a b ⊢
    exact ⟨combine _ a.1 b.1,ih a.2 b.2⟩

private theorem mergeQuery {p q h : Duo → Duo → Bool} {l r : List Batch} {k t : Key}
    (a : query l r k t p) (b : query l r k t q)
    (combine : ∀ x y,p x y → q x y → h x y) : query l r k t h := by
  simp only [query,List.all_eq_true,compare64] at a b ⊢
  intro x hx y hy
  exact mergeSweep (a x hx y hy) (b x hx y hy) (fun _ => combine _ _)

def address (x y : Duo) :=
  (((x.a*4096 + x.b)*4096 + y.a)*4096 + y.b) % 281474976710656

def gate (p : Duo → Duo → Bool) (a b : ℕ) (x y : Duo) : Bool :=
  if a ≤ address x y ∧ address x y < b then p x y else true

variable {r : Round} {db : Cache} {p : Duo → Duo → Bool} {i n lo m hi : ℕ}

theorem joinGates (a : sectionOK r db (gate p lo m) i n)
    (b : sectionOK r db (gate p m hi) i n) : sectionOK r db (gate p lo hi) i n := by
  refine mergeQuery a b ?_
  intro x y hx hy
  unfold gate at hx hy ⊢
  split
  next h =>
    rcases lt_or_ge (address x y) m with t | t
    · rwa [if_pos ⟨h.1,t⟩] at hx
    rwa [if_pos ⟨t,h.2⟩] at hy
  rfl

theorem ungate (e : sectionOK r db (gate p 0 281474976710656) i n) :
    sectionOK r db p i n := by
  have hx : gate p 0 281474976710656 = p := by
    funext x y
    exact if_pos ⟨Nat.zero_le _,Nat.mod_lt _ (by decide)⟩
  rwa [hx] at e

def skipList (p : Duo → Duo → Bool) (xs : List Ends) (x y : Duo) : Bool :=
  if (x,y) ∈ xs then true else p x y

theorem separated {xs : List Ends} (hh : ∀ t ∈ xs,p t.1 t.2)
    (he : r.check db (skipList p xs)) : r.check db p := by
  have eq : skipList p xs = p := by
    funext x y
    unfold skipList
    split
    · exact (hh _ (by assumption)).symm
    rfl
  rwa [eq] at he

end Diffraction.Atlas.Case82

