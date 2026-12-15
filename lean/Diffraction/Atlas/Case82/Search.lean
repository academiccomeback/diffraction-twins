import Diffraction.Atlas.Case82.Fast
import Diffraction.Atlas.Book

/-!
# The case 82 search implication

Each source has an independent edit budget of six. For each fixed pair
of admissible profiles, reserve the necessary population changes on the
columns that are still unknown. The test visits the column pairs outside
in. At the end it accepts the unchanged input or an entry of the public
return list. The proof below establishes that every optical return goes
through all three stages, without any assumptions about contacts.
-/

set_option autoImplicit false
namespace Diffraction.Atlas.Case82

structure Round where
  c : Duo
  d : Duo
  w : Duo
  v : Duo
  i : ℕ
  j : ℕ
  first : Key
  second : Key

def Round.check (r : Round) (db : Cache) (p : Duo → Duo → Bool) : Bool :=
  against db r.c r.d r.w r.v r.i r.j r.first r.second p

theorem Round.ok {r : Round} {db : Cache} {x y : Duo} {f : Duo → Duo → Bool}
    (h : r.check db f = true) (hs : r.first.Safe) (ht : r.second.Safe)
    (hx : x.Small) (hw : pops x = r.w) (hi : cost r.c x ≤ r.i)
    (hy : y.Small) (hv : pops y = r.v) (hj : cost r.d y ≤ r.j)
    (e : r.first.eval x = r.second.eval y) : f x y = true :=
  against_ok h hs ht hx hw hi hy hv hj e

def rimRound (t : Profiles) : Round :=
  ⟨A.rim,B.rim,t.1.rim,t.2.rim,
   6-(delta pa.mid t.1.mid + delta pa.core t.1.core),
   6-(delta pb.mid t.2.mid + delta pb.core t.2.core),.product,.product⟩

def midRound (t : Profiles) (a b : Duo) : Round :=
  ⟨A.mid,B.mid,t.1.mid,t.2.mid,
   6-paid A.rim a-delta pa.core t.1.core,
   6-paid B.rim b-delta pb.core t.2.core,second a,second b⟩

def coreRound (t : Profiles) (a b x y : Duo) : Round :=
  ⟨A.core,B.core,t.1.core,t.2.core,
   6-paid A.rim a-paid A.mid x,
   6-paid B.rim b-paid B.mid y,third a x,third b y⟩

def finish (p q : Six) : Bool :=
  if p.signature reverse == q.signature reverse then
    if p=A ∧ q=B then true else (hits 82).contains (p.encode,q.encode)
  else true

def core (db : Cache) (t : Profiles) (a b x y : Duo) : Bool :=
  (coreRound t a b x y).check db fun u v => finish ⟨a,x,u⟩ ⟨b,y,v⟩

def middle (db : Cache) (t : Profiles) (a b : Duo) : Bool :=
  (midRound t a b).check db (core db t a b)

def search (db : Cache) (t : Profiles) : Bool :=
  (rimRound t).check db (middle db t)

theorem finish_ok {p q : Six} (hp : p.Small) (hq : q.Small)
    (e : p.signature flip = q.signature flip) (h : finish p q = true) :
    (p=A ∧ q=B) ∨ (p.encode,q.encode) ∈ hits 82 := by
  rw [finish,fast_signature hp,fast_signature hq,e,if_pos (by simp)] at h
  split at h
  · exact .inl (by assumption)
  exact .inr (List.contains_iff_mem.mp h)

theorem rim_budget {p c : Six} (h : c.dist p ≤ 6) :
    cost c.rim p.rim ≤ 6 - (delta c.profile.mid p.profile.mid +
      delta c.profile.core p.profile.core) := by
  have hm : delta c.profile.mid p.profile.mid ≤ cost c.mid p.mid := delta_le _ _
  have hi : delta c.profile.core p.profile.core ≤ cost c.core p.core := delta_le _ _
  unfold Six.dist at h
  omega

theorem mid_budget {p c : Six} (hp : p.Small) (hc : c.Small) (h : c.dist p ≤ 6) :
    cost c.mid p.mid ≤ 6-paid c.rim p.rim-delta c.profile.core p.profile.core := by
  rw [paid_eq hc.1 hp.1]
  have hi : delta c.profile.core p.profile.core ≤ cost c.core p.core := delta_le _ _
  unfold Six.dist at h
  omega

theorem core_budget {p c : Six} (hp : p.Small) (hc : c.Small) (h : c.dist p ≤ 6) :
    cost c.core p.core ≤ 6-paid c.rim p.rim-paid c.mid p.mid := by
  rw [paid_eq hc.1 hp.1,paid_eq hc.2.1 hp.2.1]
  unfold Six.dist at h
  omega

theorem A_small : A.Small := by
  simp [Six.Small,Duo.Small,A]

theorem B_small : B.Small := by
  simp [Six.Small,Duo.Small,B]

theorem search_ok {db : Cache} {p q : Six} (hp : p.Small) (hq : q.Small)
    (ha : A.dist p ≤ 6) (hb : B.dist q ≤ 6)
    (he : p.signature flip = q.signature flip) (h : search db (p.profile,q.profile) = true) :
    (p=A ∧ q=B) ∨ (p.encode,q.encode) ∈ hits 82 := by
  obtain ⟨e0,e1,e2⟩ := peel hp hq he
  have a0 := rim_budget ha
  have b0 := rim_budget hb
  have a1 := mid_budget hp A_small ha
  have b1 := mid_budget hq B_small hb
  rw [popA] at a0 a1
  rw [popB] at b0 b1
  unfold search at h
  have h1 := Round.ok h Key.product_safe Key.product_safe hp.1 rfl a0 hq.1 rfl b0 e0
  unfold middle at h1
  have h2 := Round.ok h1 (second_safe hp.1) (second_safe hq.1)
    hp.2.1 rfl a1 hq.2.1 rfl b1 e1
  unfold core at h2
  have h3 := Round.ok h2 (third_safe hp.1 hp.2.1) (third_safe hq.1 hq.2.1)
    hp.2.2 rfl (core_budget hp A_small ha) hq.2.2 rfl (core_budget hq B_small hb) e2
  exact finish_ok hp hq he h3

end Diffraction.Atlas.Case82

