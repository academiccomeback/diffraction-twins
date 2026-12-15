import Diffraction.Atlas.Case82.Signature

/-!
# The projected population search

The three pairs of columns have sizes at most twelve. Changing the
population by t requires at least t toggles in that column. This gives
a small exhaustive search for the two population profiles even before
the detailed patterns within each column are considered.
-/

set_option autoImplicit false
namespace Diffraction.Atlas.Case82

/-- The source boards in the paired-column encoding. -/
def A : Six := ⟨⟨1122,1026⟩,⟨2805,1122⟩,⟨2709,2661⟩⟩
def B : Six := ⟨⟨1122,1026⟩,⟨1122,2661⟩,⟨2709,2805⟩⟩

def pa : Six := ⟨⟨4,2⟩,⟨8,4⟩,⟨6,6⟩⟩
def pb : Six := ⟨⟨4,2⟩,⟨4,6⟩,⟨6,8⟩⟩

theorem popA : A.profile = pa := by decide +kernel
theorem popB : B.profile = pb := by decide +kernel

def delta (p q : Duo) := dist p.a q.a + dist p.b q.b

theorem pop_diff (x y : ℕ) :
    dist (mass 12 x) (mass 12 y) ≤ mass 12 (x ^^^ y) := by
  have h := mass_triangle 12 x y
  have h' := mass_triangle 12 y x
  rw [Nat.xor_comm y x] at h'
  unfold dist
  omega

theorem delta_le (p q : Duo) : delta (pops p) (pops q) ≤ cost p q :=
  Nat.add_le_add (pop_diff _ _) (pop_diff _ _)

def budget (p q : Six) :=
  delta p.rim q.rim + delta p.mid q.mid + delta p.core q.core

theorem budget_le (p q : Six) : budget p.profile q.profile ≤ p.dist q :=
  Nat.add_le_add (Nat.add_le_add (delta_le _ _) (delta_le _ _)) (delta_le _ _)

def Duo.Bounded (p : Duo) := p.a ≤ 12 ∧ p.b ≤ 12
def Six.Bounded (p : Six) := p.rim.Bounded ∧ p.mid.Bounded ∧ p.core.Bounded

theorem profile_bounded (p : Six) : p.profile.Bounded :=
  ⟨⟨mass_le _ _,mass_le _ _⟩,⟨mass_le _ _,mass_le _ _⟩,mass_le _ _,mass_le _ _⟩

theorem Six.Bounded.small {p : Six} (h : p.Bounded) : p.Small := by
  simp only [Six.Small,Duo.Small]
  simp only [Six.Bounded,Duo.Bounded] at h
  omega

def nearby (x k : ℕ) := List.range' (x-k) (min 12 (x+k) + 1 - (x-k))

def options (x : Duo) (k : ℕ) : List Duo :=
  (nearby x.a k).flatMap fun a =>
    (nearby x.b (k - dist x.a a)).map fun b => ⟨a,b⟩

theorem in_nearby {x y k : ℕ} (h : y ≤ 12) (e : dist x y ≤ k) : y ∈ nearby x k := by
  rw [nearby,List.mem_range'_1]
  unfold dist at e
  omega

theorem in_options {x y : Duo} {k : ℕ} (h : y.Bounded) (e : delta x y ≤ k) :
    y ∈ options x k := by
  unfold delta at e
  exact List.mem_flatMap.mpr ⟨y.a,in_nearby h.1 (by omega),
    List.mem_map.mpr ⟨y.b,in_nearby h.2 (by omega),rfl⟩⟩

abbrev Ends := Duo × Duo
abbrev Profiles := Six × Six

def matching {α : Type} (k t : Key) (l r : List Duo) (next : Duo → Duo → List α) : List α :=
  l.flatMap fun x => r.flatMap fun y => if k.eval x == t.eval y then next x y else []

theorem in_matching {α : Type} {k t : Key} {l r : List Duo} {next : Duo → Duo → List α}
    {x y : Duo} {z : α} (hx : x ∈ l) (hy : y ∈ r) (e : k.eval x = t.eval y)
    (h : z ∈ next x y) : z ∈ matching k t l r next :=
  List.mem_flatMap.mpr ⟨_,hx,List.mem_flatMap.mpr ⟨_,hy,by simpa [e] using h⟩⟩

def rims : List Ends := matching .product .product (options pa.rim 6) (options pb.rim 6)
  (fun x y => [(x,y)])

def complete (z : Ends) : List Profiles :=
  let a := 6-delta pa.rim z.1
  let b := 6-delta pb.rim z.2
  matching (second z.1) (second z.2) (options pa.mid a) (options pb.mid b) fun x y =>
    matching (third z.1 x) (third z.2 y)
      (options pa.core (a-delta pa.mid x)) (options pb.core (b-delta pb.mid y)) fun u v =>
      let p : Six := ⟨z.1,x,u⟩
      let q : Six := ⟨z.2,y,v⟩
      if p.signature id == q.signature id then [(p,q)] else []

theorem profile_complete {p q : Six} (hp : p.Bounded) (hq : q.Bounded)
    (cp : budget pa p ≤ 6) (cq : budget pb q ≤ 6)
    (he : p.signature id = q.signature id) :
    (p.rim,q.rim) ∈ rims ∧ (p,q) ∈ complete (p.rim,q.rim) := by
  obtain ⟨e0,e1,e2⟩ := peel hp.small hq.small he
  unfold budget at cp cq
  constructor
  · exact in_matching (in_options hp.1 (by omega)) (in_options hq.1 (by omega)) e0 (by simp)
  dsimp only [complete]
  refine in_matching (in_options hp.2.1 (by omega)) (in_options hq.2.1 (by omega)) e1 ?_
  refine in_matching (in_options hp.2.2 (by omega)) (in_options hq.2.2 (by omega)) e2 ?_
  change (p,q) ∈ if p.signature id == q.signature id then [(p,q)] else []
  simp [he]

theorem admitted_profiles {p q : Six} (hp : A.dist p ≤ 6) (hq : B.dist q ≤ 6)
    (he : p.profile.signature id = q.profile.signature id) :
    (p.profile.rim,q.profile.rim) ∈ rims ∧
    (p.profile,q.profile) ∈ complete (p.profile.rim,q.profile.rim) := by
  have cp := (budget_le A p).trans hp
  have cq := (budget_le B q).trans hq
  rw [popA] at cp
  rw [popB] at cq
  exact profile_complete (profile_bounded p) (profile_bounded q) cp cq he

end Diffraction.Atlas.Case82

