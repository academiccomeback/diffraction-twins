import Diffraction.Routing.Offsets

/-! Pull a fine corner crossing back to a coarse face crossing. Loop erasure
lets each newly occupied fine site pay once. The argument works with any
number of transverse coordinates fixed throughout the walk. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Routing
open Finset
variable {ι : Type*} [DecidableEq ι] [Fintype ι] {m k : ℕ} {x : ι}
  {p q w : Point ι} {L : Lock ι} {A D T : Mask ι}

namespace Pullback

/-- The finset index records *all* visited vertices, with no repetitions. -/
private inductive Simple (x : ι) (D : Mask ι) : Mask ι → Point ι → Prop
  | start {p : Point ι} (mem : p ∈ D) (left : p x = 0) : Simple x D {p} p
  | next {p q : Point ι} {T : Mask ι} (prev : Simple x D T p)
      (mem : q ∈ D) (adj : Corner p q) (fresh : q ∉ T) : Simple x D (insert q T) q

omit [DecidableEq ι] in
private theorem Simple.subset (h : Simple x D T p) : T ⊆ D := by
  induction h with
  | start hp => exact singleton_subset_iff.mpr hp
  | next _ hq _ _ ih => exact insert_subset hq ih

omit [DecidableEq ι] in
private theorem Simple.truncate (h : Simple x D T p) (hq : q ∈ T) :
    ∃ U, Simple x D U q := by
  induction h with
  | start hp left =>
    obtain rfl := mem_singleton.mp hq
    exact ⟨_,.start hp left⟩
  | next prev mem adj fresh ih =>
    rcases mem_insert.mp hq with rfl | old
    · exact ⟨_,.next prev mem adj fresh⟩
    · exact ih old

omit [DecidableEq ι] in
private theorem erase_loops (h : Reach x Corner D p) : ∃ T, Simple x D T p := by
  induction h with
  | start hp left => exact ⟨_,.start hp left⟩
  | @next p q _ hq adj ih =>
    obtain ⟨U,hU⟩ := ih
    by_cases old : q ∈ U
    · exact hU.truncate old
    · exact ⟨_,.next hU hq adj old⟩

/-- Before reaching a tile, the number of additions pays for the distance
from the left electrode. Afterwards, remember a reachable coarse endpoint
and the number of empty fine sites since the last tile. -/
private def Paid (m : ℕ) (x : ι) (w : Point ι) (L : Lock ι) (A : Mask ι)
    (p : Point ι) (k : ℕ) : Prop :=
  p x < (k:ℤ) ∨ ∃ z u t j, u ∈ tile ι m ∧ Access x w (down m L) A z t ∧
    Near j (place m z u) p ∧ m*t+j ≤ k

private theorem Paid.fresh (h : Paid m x w L A p k) (adj : Corner p q) :
    Paid m x w L A q (k+1) := by
  rcases h with left | ⟨z,u,t,j,hu,path,near,cost⟩
  · left
    have := adj.2 x
    omega
  · exact .inr ⟨z,u,t,j+1,hu,path,near.next adj,by omega⟩

private theorem first_tile (hm : 0 < m) (valid : Valid x (spread m w) L) (ha : A ⊆ box w)
    (old : p ∈ liftMask m A ∩ scope (spread m w) L) (le : p x ≤ (k:ℤ)) :
    Paid m x w L A p k := by
  obtain ⟨occ,inside⟩ := mem_inter.mp old
  obtain ⟨z,hz,u,hu,rfl⟩ := mem_lift.mp occ
  have hz' := down_scope hm hu (ha hz) inside
  exact .inr ⟨z,u,_,0,hu,Access.left hz' (down_valid hm valid).2.1 hz,
    Near.refl _,left_cost hu (ha hz) le⟩

private theorem Paid.old (dim : Fintype.card ι ≤ 3) (hm : 0 < m)
    (valid : Valid x (spread m w) L) (ha : A ⊆ box w)
    (h : Paid m x w L A p k) (adj : Corner p q)
    (old : q ∈ liftMask m A ∩ scope (spread m w) L) :
    Paid m x w L A q k := by
  rcases h with left | ⟨z,u,t,j,hu,path,near,cost⟩
  · apply first_tile hm valid ha old
    have := adj.2 x
    omega
  obtain ⟨occ,inside⟩ := mem_inter.mp old
  obtain ⟨y,hy,v,hv,rfl⟩ := mem_lift.mp occ
  have hy' := down_scope hm hv (ha hy) inside
  have bound := route_cost dim hm hu hv (near.next adj)
  refine .inr ⟨y,v,_,0,hv,path.bridge hy' hy,Near.refl _,?_⟩
  rw [Nat.mul_add]
  omega

private theorem paid_path (dim : Fintype.card ι ≤ 3) (hm : 0 < m)
    (valid : Valid x (spread m w) L) (ha : A ⊆ box w)
    (h : Simple x D T p) :
    Paid m x w L A p (T \ (liftMask m A ∩ scope (spread m w) L)).card := by
  induction h with
  | @start p _ left =>
    by_cases old : p ∈ liftMask m A ∩ scope (spread m w) L
    · exact first_tile hm valid ha old (by omega)
    · left
      have pos := card_pos.mpr (show ({p} \ (liftMask m A ∩ scope (spread m w) L) :
          Mask ι).Nonempty from ⟨p,mem_sdiff.mpr ⟨mem_singleton_self _, old⟩⟩)
      omega
  | @next p q T _ _ adj fresh ih =>
    by_cases old : q ∈ liftMask m A ∩ scope (spread m w) L
    · rw [insert_sdiff_of_mem _ old]
      exact ih.old dim hm valid ha adj old
    · rw [insert_sdiff_of_notMem _ old, card_insert_of_notMem
        (fun h => fresh (mem_sdiff.mp h).1)]
      exact ih.fresh adj

private theorem Paid.finish (hm : 0 < m) (valid : Valid x (spread m w) L)
    (h : Paid m x w L A p k) (exit : p x+1 = spread m w x) :
    m * gapIn x Face w (down m L) A ≤ k := by
  have lower := down_valid hm valid
  rcases h with left | ⟨z,u,t,j,hu,path,near,cost⟩
  · obtain ⟨n,le,row⟩ := lower.full_row (step:=Face) A (fun h => h)
    apply le_trans (Nat.mul_le_mul_left m (row.lower.trans le))
    have pos := lower.1 x
    have nn := mul_nonneg (show 0 ≤ (m:ℤ) by omega) pos.le
    unfold spread at exit
    have e : (m:ℤ) * ((w x).toNat:ℤ) ≤ k := by
      rw [Int.toNat_of_nonneg pos.le]
      linarith
    exact_mod_cast e
  · obtain ⟨n,le,finish⟩ := path.finish (step:=Face) lower.2.1 (fun h => h)
    apply le_trans (Nat.mul_le_mul_left m (finish.lower.trans le))
    have last := right_cost hu (mem_scope.mp path.inside).1 near exit
    rw [Nat.mul_add]
    omega

/-- Each fine corner crossing using n additions supplies a coarse face
crossing with at most n/m additions in the projected slice. -/
theorem gap_bound (dim : Fintype.card ι ≤ 3) (hm : 0 < m)
    (valid : Valid x (spread m w) L) (ha : A ⊆ box w)
    (h : ConnectedWith x Corner (spread m w) L (liftMask m A) k) :
    m * gapIn x Face w (down m L) A ≤ k := by
  obtain ⟨E,_,he,p,path,exit⟩ := h
  obtain ⟨T,simple⟩ := erase_loops path
  have tally := (paid_path dim hm valid ha simple).finish hm valid exit
  rw [← he]
  apply tally.trans
  apply card_le_card
  intro q hq
  obtain ⟨t,n⟩ := mem_sdiff.mp hq
  exact (mem_union.mp (simple.subset t)).resolve_left n

end Pullback

/-- The addition bound allows any valid fixed transverse slice. -/
theorem gap_lift_slice (dim : Fintype.card ι ≤ 3) (hm : 0 < m)
    (valid : Valid x (spread m w) L) (ha : A ⊆ box w) :
    m * gapIn x Face w (down m L) A ≤ gapIn x Corner (spread m w) L (liftMask m A) :=
  Pullback.gap_bound dim hm valid ha (gapIn_spec valid _ face_corner)

/-- The unrestricted addition inequality of Theorem 7. -/
theorem gap_lift (dim : Fintype.card ι ≤ 3) (hm : 0 < m) (x : ι)
    (hw : ∀ i, 0 < w i) (ha : A ⊆ box w) :
    m * gap x Face w A ≤ gap x Corner (spread m w) (liftMask m A) := by
  have valid : Valid x (spread m w) (free ι) := by
    refine ⟨?_,rfl,?_⟩
    · intro i
      unfold spread
      exact mul_pos (by omega) (hw i)
    · intro i a h
      cases h
  have d : down m (free ι) = free ι := by funext i; simp only [down,free,Option.map_none]
  have bound := gap_lift_slice dim hm valid ha
  rw [d] at bound
  unfold gap
  exact bound

end Diffraction.Routing

