import Diffraction.Atlas.Case82.Candidates

/-!
# Reuse of certified lists

Each cached list is proved equal to the recursive enumeration at its
specific parameters. The checker rejects a request whose returned
parameters disagree. Consequently the lookup algorithm is irrelevant to
the soundness of the result.
-/

set_option autoImplicit false
namespace Diffraction.Atlas.Case82

structure Sheet where
  source : Duo
  target : Duo
  budget : ℕ
  groups : List Batch
  checked : groups = bundle (candidates source target budget)

abbrev Cache := Duo → Duo → ℕ → Sheet

theorem Sheet.valid (t : Sheet) : ∀ z ∈ t.groups, z.Valid := by
  rw [t.checked]
  exact (bundle_sound (fun _ h => candidates_small h)).1

theorem Sheet.find (t : Sheet) {p : Duo} (h : p.Small)
    (hw : pops p = t.target) (hk : cost t.source p ≤ t.budget) : Finds t.groups p := by
  rw [t.checked]
  exact (bundle_sound (fun _ h => candidates_small h)).2 _ (candidates_complete h hw hk)

def usingSheet (db : Cache) (c w : Duo) (k : ℕ) (p : List Batch → Bool) : Bool :=
  let t := db c w k
  if c = t.source ∧ w = t.target ∧ k = t.budget then p t.groups else false

theorem usingSheet_ok {db : Cache} {c w : Duo} {k : ℕ} {p : List Batch → Bool} {z : Duo}
    (h : usingSheet db c w k p = true) (hz : z.Small)
    (hw : pops z = w) (hk : cost c z ≤ k) :
    ∃ l, (∀ x ∈ l,x.Valid) ∧ Finds l z ∧ p l = true := by
  let t := db c w k
  change (if c=t.source ∧ w=t.target ∧ k=t.budget then p t.groups else false) = true at h
  split at h
  next he =>
    refine ⟨_,t.valid,t.find hz (hw.trans he.2.1) ?_,h⟩
    rwa [← show c=t.source from he.1,← show k=t.budget from he.2.2]
  contradiction

def against (db : Cache) (c d w v : Duo) (i j : ℕ) (k t : Key)
    (p : Duo → Duo → Bool) : Bool :=
  usingSheet db c w i fun left =>
    usingSheet db d v j fun right =>
      query left right k t p

theorem against_ok {db : Cache} {c d w v x y : Duo} {i j : ℕ} {k t : Key}
    {p : Duo → Duo → Bool} (h : against db c d w v i j k t p = true)
    (hk : k.Safe) (ht : t.Safe)
    (hx : x.Small) (hw : pops x = w) (hi : cost c x ≤ i)
    (hy : y.Small) (hv : pops y = v) (hj : cost d y ≤ j)
    (e : k.eval x = t.eval y) : p x y = true := by
  obtain ⟨_,hl,hx',h'⟩ := usingSheet_ok h hx hw hi
  obtain ⟨_,hr,hy',h''⟩ := usingSheet_ok h' hy hv hj
  exact query_ok hl hr hk ht h'' hx' hy' e

end Diffraction.Atlas.Case82

