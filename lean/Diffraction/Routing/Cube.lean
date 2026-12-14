import Diffraction.Routing.Theorem7

/-! Enlarge a corner walk by replacing each unit site with a cube of side
m. Simultaneous coordinate steps traverse any one cube in at most m sites. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Routing
open Finset
variable {ι : Type*} {m k t c : ℕ} {p q r s w : Point ι} {A : Mask ι} {x : ι}

def Cube (m : ℕ) (p r : Point ι) : Prop :=
  ∀ i, (m:ℤ)*p i ≤ r i ∧ r i < (m:ℤ)*p i + m

theorem Cube.close (hr : Cube m p r) (hs : Cube m p s) : Near (m-1) r s := by
  intro i
  have := hr i
  have := hs i
  omega

private def toward (a b : ℤ) := if a < b then b-1 else if b < a then b+1 else b

private theorem Cube.predecessor (hr : Cube m p r) (hs : Cube m p s) (ne : r ≠ s)
    (h : Near (k+1) r s) : ∃ y, Cube m p y ∧ Corner y s ∧ Near k r y := by
  refine ⟨fun i => toward (r i) (s i),?_,⟨?_,?_⟩,?_⟩
  · intro i
    have := hr i
    have := hs i
    dsimp only [toward]
    split_ifs <;> omega
  · intro e
    apply ne
    funext i
    have hi := congrFun e i
    unfold toward at hi
    split_ifs at hi <;> omega
  · intro i
    dsimp only [toward]
    split_ifs <;> omega
  · intro i
    have := h i
    dsimp only [toward]
    split_ifs <;> omega

private theorem Cube.join (hm : 0 < m) (adj : Corner p q) :
    ∃ u v, Cube m p u ∧ Cube m q v ∧ Corner u v := by
  let u := fun i => (m:ℤ)*p i + if p i < q i then (m:ℤ)-1 else 0
  let v := fun i => (m:ℤ)*q i + if q i < p i then (m:ℤ)-1 else 0
  have delta (i : ι) : v i - u i = q i - p i := by
    have := adj.2 i
    unfold v u
    rcases lt_trichotomy (p i) (q i) with lt | eq | gt
    · rw [if_pos lt, if_neg (by omega : ¬ q i < p i), show q i = p i+1 by omega]
      ring
    · rw [eq]
      simp
    · rw [if_pos gt, if_neg (by omega : ¬ p i < q i), show p i = q i+1 by omega]
      ring
  refine ⟨u,v,?_,?_,⟨?_,?_⟩⟩
  · intro i
    unfold u
    split <;> omega
  · intro i
    unfold v
    split <;> omega
  · intro e
    apply adj.1
    funext i
    have := delta i
    rw [e] at this
    omega
  · intro i
    have := delta i
    have := adj.2 i
    omega

variable [DecidableEq ι] [Fintype ι]

theorem cube_box (hp : p ∈ box (spread 1 w)) (hr : Cube m p r) :
    r ∈ box (spread m w) := by
  apply mem_box.mpr
  intro i
  obtain ⟨lo,hi⟩ := mem_box.mp hp i
  unfold spread at hi ⊢
  have hm : 0 ≤ (m:ℤ) := by omega
  have := hr i
  have := mul_nonneg hm lo
  have ht := mul_le_mul_of_nonneg_left (show p i + 1 ≤ 3*w i by simp only [Nat.cast_one] at hi; omega) hm
  constructor <;> nlinarith

/-- The cube over any occupied site in L₁(A) is contained in Lₘ(A). -/
theorem cube_lift (hp : p ∈ liftMask 1 A) (hr : Cube m p r) : r ∈ liftMask m A := by
  obtain ⟨z,hz,u,hu,rfl⟩ := mem_lift.mp hp
  let v := fun i => r i - 3*(m:ℤ)*z i
  refine mem_lift.mpr ⟨z,hz,v,?_,by funext i; simp [place,v]⟩
  have bound (i : ι) : (m:ℤ)*u i ≤ v i ∧ v i < (m:ℤ)*u i + m := by
    have hi := hr i
    simp only [place,Nat.cast_one] at hi
    unfold v
    constructor <;> nlinarith
  have central (i : ι) (hi : Middle 1 (u i)) : Middle m (v i) := by
    have b := bound i
    unfold Middle at *
    rw [show u i = 1 by omega, mul_one] at b
    omega
  rw [mem_tile] at hu ⊢
  refine ⟨fun i => ?_,fun i j h => (hu.2 i j h).imp (central i) (central j)⟩
  have b := bound i
  have hi := hu.1 i
  have := mul_nonneg (show 0 ≤ (m:ℤ) by omega) hi.1
  have := mul_le_mul_of_nonneg_left (show u i ≤ 2 by omega) (show 0 ≤ (m:ℤ) by omega)
  constructor <;> linarith

/-- A corner walk with a finite witness for its added sites. -/
def Budget (x : ι) (w : Point ι) (A : Mask ι) (p : Point ι) (k : ℕ) : Prop :=
  ∃ E ⊆ box w \ A, E.card ≤ k ∧ Reach x Corner (A ∪ E) p

theorem Budget.increase (h : Budget x w A p k) (le : k ≤ t) : Budget x w A p t := by
  obtain ⟨E,sub,cost,path⟩ := h
  exact ⟨E,sub,cost.trans le,path⟩

private theorem Budget.start (hp : p ∈ box w) (price : p ∈ A ∨ c = 1)
    (left : p x = 0) : Budget x w A p c := by
  by_cases old : p ∈ A
  · exact ⟨∅,empty_subset _,by simp,.start (mem_union_left _ old) left⟩
  exact ⟨{p},singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hp,old⟩),
    by rw [price.resolve_left old,card_singleton],.start (mem_union_right _ (mem_singleton_self _)) left⟩

private theorem Budget.next (h : Budget x w A p k) (hq : q ∈ box w)
    (price : q ∈ A ∨ c = 1) (adj : Corner p q) : Budget x w A q (k+c) := by
  obtain ⟨E,sub,cost,path⟩ := h
  by_cases old : q ∈ A
  · exact ⟨E,sub,by omega,.next path (mem_union_left _ old) adj⟩
  rw [price.resolve_left old]
  refine ⟨insert q E,insert_subset (mem_sdiff.mpr ⟨hq,old⟩) sub,
    (card_insert_le _ _).trans (Nat.add_le_add_right cost _),?_⟩
  exact .next (path.mono (union_subset_union (Subset.refl _) (subset_insert _ _)))
    (mem_union_right _ (mem_insert_self _ _)) adj

private theorem Budget.walk (hp : p ∈ box (spread 1 w))
    (price : ∀ u, Cube m p u → u ∈ A ∨ c = 1)
    (hr : Cube m p r) (hs : Cube m p s) (near : Near t r s)
    (h : Budget x (spread m w) A r k) : Budget x (spread m w) A s (k+t*c) := by
  induction t generalizing s with
  | zero =>
    have eq : r = s := by funext i; have := near i; omega
    simpa [← eq] using h
  | succ t ih =>
    by_cases eq : r = s
    · subst s
      exact h.increase (by omega)
    obtain ⟨u,hu,adj,ne⟩ := Cube.predecessor hr hs eq near
    rw [Nat.succ_mul, ← Nat.add_assoc]
    exact (ih hu ne).next (cube_box hp hs) (price s hs) adj

def Covered (m : ℕ) (x : ι) (w : Point ι) (A : Mask ι) (p : Point ι) (k : ℕ) : Prop :=
  ∀ r, Cube m p r → Budget x (spread m w) A r (m*k)

theorem Covered.start (hm : 0 < m) (hp : p ∈ box (spread 1 w)) (left : p x = 0)
    (price : ∀ u, Cube m p u → u ∈ A ∨ c = 1) : Covered m x w A p c := by
  let r := fun i => (m:ℤ)*p i
  have hr : Cube m p r := fun i => by unfold r; omega
  have entry := Budget.start (x:=x) (cube_box hp hr) (price _ hr) (by simp [r,left])
  intro s hs
  have h := entry.walk hp price hr hs (hr.close hs)
  rw [add_comm, ← Nat.succ_mul, show (m-1).succ = m by omega] at h
  exact h

theorem Covered.next (hm : 0 < m) (h : Covered m x w A p k) (adj : Corner p q)
    (hq : q ∈ box (spread 1 w)) (price : ∀ u, Cube m q u → u ∈ A ∨ c = 1) :
    Covered m x w A q (k+c) := by
  obtain ⟨u,v,hu,hv,join⟩ := Cube.join hm adj
  have entry := (h u hu).next (cube_box hq hv) (price v hv) join
  intro s hs
  have path := entry.walk hq price hv hs (hv.close hs)
  rw [add_assoc,add_comm c, ← Nat.succ_mul, show (m-1).succ = m by omega, ← Nat.mul_add] at path
  exact path

theorem Covered.finish (hm : 0 < m) (h : Covered m x w A p k)
    (exit : p x + 1 = spread 1 w x) (ha : A ⊆ box (spread m w)) :
    gap x Corner (spread m w) A ≤ m*k := by
  let r := fun i => (m:ℤ)*p i + (m:ℤ)-1
  have hr : Cube m p r := fun i => by unfold r; omega
  obtain ⟨E,sub,cost,path⟩ := h _ hr
  have done : ConnectedWith x Corner (spread m w) (free ι) A E.card := by
    rw [ConnectedWith,scope_free,inter_eq_left.mpr ha]
    refine ⟨E,sub,rfl,r,path,?_⟩
    unfold spread at exit ⊢
    unfold r
    simp only [Nat.cast_one] at exit
    have := congrArg (fun z : ℤ => (m:ℤ)*z) exit
    nlinarith
  exact done.lower.trans cost

end Diffraction.Routing
