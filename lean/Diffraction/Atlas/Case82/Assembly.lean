import Diffraction.Atlas.Case82.Bands

/-!
# Assembly of case 82 certificates

Each proposition is indexed by the input data, so that assembling
adjacent intervals requires only arithmetic on their endpoints.
In particular the kernel can reuse the completed subproofs without
evaluating their Boolean tests again.
-/

set_option autoImplicit false
namespace Diffraction.Atlas.Case82

structure Covered (r : Round) (db : Cache) (p : Duo → Duo → Bool) (i n : ℕ) : Prop where
  holds : sectionOK r db p i n

structure Finished (r : Round) (db : Cache) (p : Duo → Duo → Bool) : Prop where
  holds : r.check db p

structure Branch (p : Duo → Duo → Bool) (x y : Duo) : Prop where
  holds : p x y

structure Passed (db : Cache) (t : Profiles) : Prop where
  holds : search db t

variable {r : Round} {db : Cache} {p : Duo → Duo → Bool} {i n m lo hi : ℕ}
    {t : Profiles} {a b x y : Duo}

theorem extend (a : Covered r db p i n) (b : Covered r db p (i+n) m) :
    Covered r db p i (n+m) := ⟨joinSections a.holds b.holds⟩

theorem merge (a : Covered r db (gate p lo m) i n) (b : Covered r db (gate p m hi) i n) :
    Covered r db (gate p lo hi) i n := ⟨joinGates a.holds b.holds⟩

theorem fullRange (a : Covered r db (gate p 0 281474976710656) i n) :
    Covered r db p i n := ⟨ungate a.holds⟩

theorem completeRound (h : groups r db n) (a : Covered r db p 0 n) :
    Finished r db p := ⟨checked h a.holds⟩

theorem restore {xs : List Ends} (hh : ∀ t ∈ xs,Branch p t.1 t.2)
    (he : Finished r db (skipList p xs)) : Finished r db p :=
  ⟨separated (xs := xs) (fun t ht => (hh t ht).holds) he.holds⟩

theorem innerBranch
    (h : Finished (coreRound t a b x y) db (fun i j => finish ⟨a,x,i⟩ ⟨b,y,j⟩)) :
    Branch (core db t a b) x y := ⟨h.holds⟩

theorem outerBranch (h : Finished (midRound t a b) db (core db t a b)) :
    Branch (middle db t) a b := ⟨h.holds⟩

theorem finishedProfile (h : Finished (rimRound t) db (middle db t)) :
    Passed db t := ⟨h.holds⟩

end Diffraction.Atlas.Case82

