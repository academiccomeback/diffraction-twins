import Diffraction.Routing.Basic

/-! Coarse Manhattan walks. Witness every cost bound by an actual finite
set of newly occupied sites and a left-to-right reachability proof. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Routing
open Finset Function
variable {ι : Type*} [DecidableEq ι] [Fintype ι] {x : ι}
  {w p q : Point ι} {A : Mask ι} {L : Lock ι} {k : ℕ}

/-- Constraints leave the crossing axis free and fix other coordinates
only within the box. -/
def Valid (x : ι) (w : Point ι) (L : Lock ι) : Prop :=
  (∀ i, 0 < w i) ∧ L x = none ∧ ∀ i a, L i = some a → 0 ≤ a ∧ a < w i

def taxi (p q : Point ι) : ℕ := ∑ i, (p i - q i).natAbs

omit [DecidableEq ι] in
@[simp] theorem taxi_self (p : Point ι) : taxi p p = 0 := by simp [taxi]

omit [DecidableEq ι] in
theorem taxi_line (x : ι) (e : ∀ i, i ≠ x → p i = q i) :
    taxi p q = (p x - q x).natAbs := by
  rw [taxi, sum_eq_single x]
  · intros i _ hi
    simp [e i hi]
  · simp

/-- Walk backward one face step from q toward p, staying inside their
coordinate intervals. In particular every fixed coordinate is unchanged. -/
theorem predecessor (hp : p ∈ scope w L) (hq : q ∈ scope w L) (ne : p ≠ q) :
    ∃ r ∈ scope w L, Face r q ∧ taxi p r + 1 = taxi p q := by
  obtain ⟨i,h⟩ := Function.ne_iff.mp ne
  let t := if p i < q i then q i-1 else q i+1
  let r := update q i t
  have ri : r i = t := update_self _ _ _
  have rest (j : ι) (hj : j ≠ i) : r j = q j := update_of_ne hj _ _
  have hl : L i = none := by
    cases e : L i with
    | none => rfl
    | some a =>
      exact False.elim (h (((mem_scope.mp hp).2 i a e).trans ((mem_scope.mp hq).2 i a e).symm))
  refine ⟨r,mem_scope.mpr ⟨mem_box.mpr ?_,?_⟩,⟨i,?_,fun j hj => (rest j hj).symm⟩,?_⟩
  · intro j
    have uj := mem_box.mp (mem_scope.mp hq).1 j
    by_cases eq : j = i
    · subst j
      have := mem_box.mp (mem_scope.mp hp).1 i
      rw [ri]
      unfold t
      split <;> omega
    · rwa [rest j eq]
  · intro j a e
    have hj : j ≠ i := by rintro rfl; rw [hl] at e; contradiction
    rw [rest j hj]
    exact (mem_scope.mp hq).2 j a e
  · rw [ri]
    unfold t
    split <;> omega
  · unfold taxi
    rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ (fun j => (p j - q j).natAbs)
      (mem_univ i)]
    have e : (∑ j ∈ univ.erase i, (p j - r j).natAbs) =
        ∑ j ∈ univ.erase i, (p j - q j).natAbs :=
      sum_congr rfl fun j hj => by rw [rest j (mem_erase.mp hj).1]
    rw [ri,e]
    unfold t
    split <;> omega

/-- A face walk from an electrode to p using at most k new sites. -/
def Access (x : ι) (w : Point ι) (L : Lock ι) (A : Mask ι) (p : Point ι) (k : ℕ) : Prop :=
  ∃ E ⊆ scope w L \ A, E.card ≤ k ∧ Reach x Face ((A ∩ scope w L) ∪ E) p

theorem Access.inside (h : Access x w L A p k) : p ∈ scope w L := by
  obtain ⟨_,sub,_,reach⟩ := h
  rcases mem_union.mp reach.mem with a | e
  · exact (mem_inter.mp a).2
  · exact (mem_sdiff.mp (sub e)).1

theorem Access.increase {l : ℕ} (h : Access x w L A p k) (le : k ≤ l) :
    Access x w L A p l := by
  obtain ⟨E,sub,cost,path⟩ := h
  exact ⟨E,sub,cost.trans le,path⟩

theorem Access.start_free (hp : p ∈ scope w L) (occ : p ∈ A) (left : p x = 0) :
    Access x w L A p 0 := by
  exact ⟨∅,empty_subset _,le_rfl,.start (mem_union_left _ (mem_inter.mpr ⟨occ,hp⟩)) left⟩

theorem Access.start (hp : p ∈ scope w L) (left : p x = 0) : Access x w L A p 1 := by
  by_cases occ : p ∈ A
  · exact (Access.start_free hp occ left).increase (by decide)
  exact ⟨{p},singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hp,occ⟩),by simp,
    .start (mem_union_right _ (mem_singleton_self _)) left⟩

theorem Access.next_free (h : Access x w L A p k) (hq : q ∈ scope w L)
    (occ : q ∈ A) (adj : Face p q) : Access x w L A q k := by
  obtain ⟨E,sub,cost,path⟩ := h
  exact ⟨E,sub,cost,.next path (mem_union_left _ (mem_inter.mpr ⟨occ,hq⟩)) adj⟩

theorem Access.next (h : Access x w L A p k) (hq : q ∈ scope w L) (adj : Face p q) :
    Access x w L A q (k+1) := by
  by_cases occ : q ∈ A
  · exact (h.next_free hq occ adj).increase (Nat.le_succ _)
  obtain ⟨E,sub,cost,path⟩ := h
  refine ⟨insert q E,insert_subset (mem_sdiff.mpr ⟨hq,occ⟩) sub,
    (card_insert_le _ _).trans (Nat.add_le_add_right cost _),?_⟩
  exact .next (path.mono (union_subset_union (Subset.refl _) (subset_insert _ _)))
    (mem_union_right _ (mem_insert_self _ _)) adj

theorem Access.walk (h : Access x w L A p k) (hq : q ∈ scope w L) :
    Access x w L A q (k + taxi p q) := by
  generalize hd : taxi p q = d
  induction d generalizing q with
  | zero =>
    by_cases e : p = q
    · subst q
      exact h
    obtain ⟨r,_,_,le⟩ := predecessor h.inside hq e
    omega
  | succ d ih =>
    have ne : p ≠ q := by rintro rfl; simp at hd
    obtain ⟨r,hr,adj,eq⟩ := predecessor h.inside hq ne
    exact (ih hr (by omega)).next hq adj

/-- On reaching an originally occupied endpoint, only the intermediate
sites can require additions. -/
theorem Access.bridge (h : Access x w L A p k) (hq : q ∈ scope w L) (occ : q ∈ A) :
    Access x w L A q (k + (taxi p q - 1)) := by
  by_cases e : p = q
  · subst q
    simpa using h
  obtain ⟨r,hr,adj,eq⟩ := predecessor h.inside hq e
  rw [← eq,Nat.add_sub_cancel]
  exact (h.walk hr).next_free hq occ adj

theorem move_x (hp : p ∈ scope w L) (hx : L x = none) (a : ℤ)
    (ha : 0 ≤ a ∧ a < w x) : update p x a ∈ scope w L := by
  rw [mem_scope,mem_box]
  constructor
  · intro i
    by_cases e : i = x
    · simpa only [e,update_self] using ha
    rw [update_of_ne e]
    exact mem_box.mp (mem_scope.mp hp).1 i
  · intro i c e
    have ne : i ≠ x := by rintro rfl; rw [hx] at e; contradiction
    rw [update_of_ne ne]
    exact (mem_scope.mp hp).2 i c e

theorem Access.left (hp : p ∈ scope w L) (hx : L x = none) (occ : p ∈ A) :
    Access x w L A p (p x).toNat := by
  have px := mem_box.mp (mem_scope.mp hp).1 x
  by_cases h : p x = 0
  · simpa [h] using Access.start_free hp occ h
  have hl := move_x hp hx 0 (by omega)
  have cost := (Access.start (A:=A) (x:=x) hl (update_self _ _ _)).bridge hp occ
  rw [taxi_line x (fun _ h => update_of_ne h _ _), update_self] at cost
  exact cost.increase (by omega)

def ConnectedWith (x : ι) (step : Point ι → Point ι → Prop) (w : Point ι)
    (L : Lock ι) (A : Mask ι) (k : ℕ) : Prop :=
  ∃ E ⊆ scope w L \ A, E.card = k ∧ Cross x step w ((A ∩ scope w L) ∪ E)

theorem Access.finish {step : Point ι → Point ι → Prop} (h : Access x w L A p k)
    (hx : L x = none) (superset : ∀ {r s}, Face r s → step r s) :
    ∃ n ≤ k + (w x-1-p x).toNat, ConnectedWith x step w L A n := by
  have px := mem_box.mp (mem_scope.mp h.inside).1 x
  have hr := move_x h.inside hx (w x-1) (by omega)
  have cost := h.walk hr
  rw [taxi_line x (fun _ h => (update_of_ne h _ _).symm),update_self] at cost
  obtain ⟨E,sub,size,reach⟩ := cost
  refine ⟨E.card,by omega,E,sub,rfl,_,reach.rel superset,?_⟩
  simp

theorem Valid.full_row {step : Point ι → Point ι → Prop} (h : Valid x w L)
    (A : Mask ι) (superset : ∀ {r s}, Face r s → step r s) :
    ∃ n ≤ (w x).toNat, ConnectedWith x step w L A n := by
  let p : Point ι := fun i => (L i).getD 0
  have hp : p ∈ scope w L := by
    rw [mem_scope,mem_box]
    constructor
    · intro i
      cases e : L i with
      | none => simpa [p,e] using h.1 i
      | some a => simpa [p,e] using h.2.2 i a e
    · exact fun i a e => by simp [p,e]
  have left : p x = 0 := by simp [p,h.2.1]
  obtain ⟨n,cost,cross⟩ := (Access.start (A:=A) hp left).finish h.2.1 superset
  exact ⟨n,by have := h.1 x; omega,cross⟩

theorem gapIn_spec {step : Point ι → Point ι → Prop} (h : Valid x w L)
    (A : Mask ι) (superset : ∀ {r s}, Face r s → step r s) :
    ConnectedWith x step w L A (gapIn x step w L A) := by
  obtain ⟨n,_,path⟩ := h.full_row A superset
  exact Nat.sInf_mem (s := {t | ConnectedWith x step w L A t}) ⟨n,path⟩

theorem ConnectedWith.lower {step : Point ι → Point ι → Prop}
    (h : ConnectedWith x step w L A k) : gapIn x step w L A ≤ k :=
  Nat.sInf_le (s := {t | ConnectedWith x step w L A t}) h

end Diffraction.Routing

