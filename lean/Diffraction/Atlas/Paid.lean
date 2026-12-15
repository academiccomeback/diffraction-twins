import Diffraction.Atlas.Flood

set_option autoImplicit false
noncomputable section
namespace Diffraction.Atlas
open Finset Routing

open Enumeration Enumeration.Manifest Enumeration.Grid


/-! Shortest repair distances. A new vertex is paid for only once even if
a witness revisits it. Erasing a nominated site from the prefix of a
walk is the key step in the converse. -/

variable {s : Shape} {r : Rule} {m k : ℕ} {p q : Point Axis}
    {A E : Routing.Mask Axis}

def Paid (s : Shape) (r : Rule) (m k : ℕ) (p : Point Axis) : Prop :=
  ∃ E ⊆ box (dims s), E.card ≤ k ∧ Reach 0 (Arc r) (pixels s m ∪ E) p

theorem Paid.mem (h : Paid s r m k p) : p ∈ box (dims s) := by
  obtain ⟨_,e,_,t⟩ := h
  exact (mem_union.mp t.mem).elim (fun a => inside _ _ a) (fun a => e a)

theorem Paid.more (h : Paid s r m k p) : Paid s r m (k+1) p := by
  obtain ⟨e,u,v,t⟩ := h
  exact ⟨e,u,by omega,t⟩

theorem Paid.next (h : Paid s r m k p) (hq : q ∈ pixels s m) (e : Arc r p q) :
    Paid s r m k q := by
  obtain ⟨E,hE,n,t⟩ := h
  exact ⟨E,hE,n,t.next (mem_union_left _ hq) e⟩

theorem Paid.buy (h : Paid s r m k p) (hq : q ∈ box (dims s)) (e : Arc r p q) :
    Paid s r m (k+1) q := by
  obtain ⟨E,hE,n,t⟩ := h
  refine ⟨insert q E,insert_subset hq hE,(card_insert_le _ _).trans (by omega),?_⟩
  apply Reach.next (p:=p) _ (mem_union_right _ (mem_insert_self _ _)) e
  exact t.mono (union_subset_union (Subset.refl _) (subset_insert _ _))

theorem before_first (h : Reach 0 (Arc r) A p) (q : Point Axis) :
    Reach 0 (Arc r) (A.erase q) p ∨ q 0 = 0 ∨
      ∃ u, Reach 0 (Arc r) (A.erase q) u ∧ Arc r u q := by
  induction h with
  | @start v hv hx =>
    by_cases e : v = q
    · exact .inr (.inl (e ▸ hx))
    exact .inl (.start (mem_erase.mpr ⟨e,hv⟩) hx)
  | @next u v _ hv e ih =>
    rcases ih with live|prev
    · by_cases eq : v = q
      · subst v
        exact .inr (.inr ⟨u,live,e⟩)
      exact .inl (live.next (mem_erase.mpr ⟨eq,hv⟩) e)
    exact .inr prev

theorem arrival (h : Reach 0 (Arc r) (pixels s m ∪ E) q) :
    q 0 = 0 ∨ ∃ u, Reach 0 (Arc r) (pixels s m ∪ E.erase q) u ∧ Arc r u q := by
  rcases before_first h q with live|a|⟨u,t,b⟩
  · exact ((mem_erase.mp live.mem).1 rfl).elim
  · exact .inl a
  exact .inr ⟨u,t.mono (by
    intro v hv
    obtain ⟨e,hv⟩ := mem_erase.mp hv
    exact mem_union.mpr ((mem_union.mp hv).imp id (fun z => mem_erase.mpr ⟨e,z⟩))),b⟩

theorem layers_small (ok : graphs s = true) (k : ℕ) : layers s r m k < 2^s.volume := by
  induction k with
  | zero => exact flood_bound ok (seed_bound _ _) _
  | succ k ih => exact flood_bound ok (Nat.or_lt_two_pow marks_small (grow_bound ok ih)) _

theorem layers_paid (ok : graphs s = true) (h : p ∈ pixels s (layers s r m k)) :
    Paid s r m k p := by
  induction k generalizing p with
  | zero =>
    exact ⟨∅,empty_subset _,le_rfl,((reach_iff ok).mp h).mono subset_union_left⟩
  | succ k ih =>
    have z := layers_small (r:=r) (m:=m) ok k
    rw [layers] at h
    refine flood_induction ok (Nat.or_lt_two_pow (show loX s < 2^s.volume from marks_small)
      (grow_bound (r:=r) ok z)) ?_ Paid.next _ p h
    intro v hv
    have b := inside _ _ hv
    rcases in_or.mp hv with left|rest
    · exact ⟨{v},singleton_subset_iff.mpr b,by simp,
        .start (mem_union_right _ (mem_singleton_self _)) (left_iff.mp left).2⟩
    obtain ⟨u,hu,edge⟩ := (mem_grow ok z b).mp rest
    rcases edge with rfl|adj
    · exact (ih hu).more
    exact (ih hu).buy b adj

theorem paid_layers (ok : graphs s = true) (h : Paid s r m k p) :
    p ∈ pixels s (layers s r m k) := by
  induction k generalizing p with
  | zero =>
    obtain ⟨E,_,z,t⟩ := h
    have e := card_eq_zero.mp (Nat.eq_zero_of_le_zero z)
    rw [e,union_empty] at t
    exact (reach_iff ok).mpr t
  | succ k ih =>
    have z := layers_small (r:=r) (m:=m) ok k
    let a := loX s ||| grow s r (layers s r m k)
    have ha : a < 2^s.volume := Nat.or_lt_two_pow marks_small (grow_bound ok z)
    have entry {E : Routing.Mask Axis} {v} (e : v ∈ E) (sub : E ⊆ box (dims s)) (n : E.card ≤ k+1)
        (t : Reach 0 (Arc r) (pixels s m ∪ E) v) : v ∈ pixels s a := by
      rcases arrival t with left|⟨u,hu,adj⟩
      · exact in_or.mpr (.inl (left_iff.mpr ⟨sub e,left⟩))
      have smaller : (E.erase v).card ≤ k := by rw [card_erase_of_mem e];omega
      have prev := ih (show Paid s r m k u from ⟨_,(erase_subset _ _).trans sub,smaller,hu⟩)
      exact in_or.mpr (.inr ((mem_grow ok z (sub e)).mpr ⟨u,prev,.inr adj⟩))
    obtain ⟨D,sub,n,t⟩ := h
    rw [layers]
    induction t with
    | start hp hx =>
      exact flood_more _ (in_or.mpr (.inl (left_iff.mpr ⟨union_subset (inside _ _) sub hp,hx⟩)))
    | @next u v prev hv adj steps =>
      rcases mem_union.mp hv with old|e
      · exact flood_step ok ha steps old adj
      exact flood_more _ (entry e sub n (prev.next hv adj))

theorem can_iff (ok : graphs s = true) :
    can s r m k = true ↔ ∃ E ⊆ box (dims s), E.card ≤ k ∧
      Cross 0 (Arc r) (dims s) (pixels s m ∪ E) := by
  rw [can,bne_iff_ne,at_right]
  constructor
  · rintro ⟨p,hp,e⟩
    obtain ⟨E,he,n,t⟩ := layers_paid ok hp
    exact ⟨E,he,n,p,t,e⟩
  rintro ⟨E,he,n,p,t,e⟩
  exact ⟨p,paid_layers ok ⟨E,he,n,t⟩,e⟩

end Diffraction.Atlas
