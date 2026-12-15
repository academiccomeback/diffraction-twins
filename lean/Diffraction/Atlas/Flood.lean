import Diffraction.Atlas.Steps

set_option autoImplicit false
noncomputable section
namespace Diffraction.Atlas
open Finset Routing

open Enumeration Enumeration.Manifest Enumeration.Grid


/-! Repeated union terminates after at most one step per vertex, even if
the seed contains extra (paid) vertices outside the original mask. -/

variable {s : Shape} {r : Rule} {m a k : ℕ} {p q : Point Axis}

theorem visit_more : pixels s a ⊆ pixels s (visit s r m a) :=
  fun _ h => in_or.mpr (.inl h)

theorem visit_bound (ok : graphs s = true) (h : a < 2^s.volume) :
    visit s r m a < 2^s.volume :=
  Nat.or_lt_two_pow h (Nat.and_lt_two_pow m (grow_bound ok h))

theorem progress (ok : graphs s = true) (h : a < 2^s.volume) (e : visit s r m a ≠ a) :
    (pixels s a).card < (pixels s (visit s r m a)).card :=
  card_lt_card ⟨visit_more,fun b => e (pixels_inj (visit_bound ok h) h
    (Subset.antisymm b visit_more))⟩

theorem flood_more (n : ℕ) : pixels s a ⊆ pixels s (flood s r m n a) := by
  induction n generalizing a with
  | zero => exact Subset.refl _
  | succ n ih =>
    rw [flood]
    split
    · exact Subset.refl _
    exact visit_more.trans ih

theorem flood_bound (ok : graphs s = true) (h : a < 2^s.volume) (n : ℕ) :
    flood s r m n a < 2^s.volume := by
  induction n generalizing a with
  | zero => exact h
  | succ n ih =>
    rw [flood]
    split
    · exact h
    exact ih (visit_bound ok h)

theorem settled (ok : graphs s = true) (h : a < 2^s.volume) (n : ℕ)
    (fuel : s.volume ≤ (pixels s a).card + n) :
    visit s r m (flood s r m n a) = flood s r m n a := by
  induction n generalizing a with
  | zero =>
    rw [flood]
    by_contra ne
    have := progress ok h ne
    have := card_pixels s (visit s r m a)
    omega
  | succ n ih =>
    rw [flood]
    split
    · exact eq_of_beq (by assumption)
    · rename_i e
      apply ih (visit_bound ok h)
      have := progress ok h (show visit s r m a ≠ a by
        intro z
        exact e (by rw [z]; exact beq_self_eq_true _))
      omega

theorem flood_step (ok : graphs s = true) (h : a < 2^s.volume)
    (hp : p ∈ pixels s (flood s r m s.volume a)) (hq : q ∈ pixels s m)
    (adj : Arc r p q) : q ∈ pixels s (flood s r m s.volume a) := by
  rw [← settled (m:=m) (r:=r) ok h s.volume (by omega)]
  exact in_or.mpr (.inr (in_and.mpr ⟨hq,
    (mem_grow ok (flood_bound ok h _) (inside _ _ hq)).mpr ⟨p,hp,.inr adj⟩⟩))

theorem flood_induction (ok : graphs s = true) (h : a < 2^s.volume)
    {P : Point Axis → Prop} (base : ∀ u ∈ pixels s a, P u)
    (step : ∀ {u v}, P u → v ∈ pixels s m → Arc r u v → P v)
    (n : ℕ) (q : Point Axis) (hq : q ∈ pixels s (flood s r m n a)) : P q := by
  induction n generalizing a with
  | zero => exact base q hq
  | succ n ih =>
    rw [flood] at hq
    split at hq
    · exact base q hq
    refine ih (visit_bound ok h) ?_ hq
    intro v hv
    rcases in_or.mp hv with x|x
    · exact base _ x
    obtain ⟨mv,gv⟩ := in_and.mp x
    obtain ⟨u,hu,e⟩ := (mem_grow ok h (inside _ _ mv)).mp gv
    rcases e with rfl|adj
    · exact base _ hu
    exact step (base _ hu) mv adj

theorem seed_bound (s : Shape) (m : ℕ) : m &&& loX s < 2^s.volume :=
  Nat.and_lt_two_pow _ marks_small

theorem reach_iff (ok : graphs s = true) :
    p ∈ pixels s (live s r m) ↔ Reach 0 (Arc r) (pixels s m) p := by
  constructor
  · intro h
    refine flood_induction ok (seed_bound s m) ?_ (fun old mem e => .next old mem e) _ p h
    intro u hu
    obtain ⟨a,b⟩ := in_and.mp hu
    exact .start a (left_iff.mp b).2
  intro h
  induction h with
  | start hp hx =>
    exact flood_more _ (in_and.mpr ⟨hp,left_iff.mpr ⟨inside _ _ hp,hx⟩⟩)
  | next _ hq adj ih => exact flood_step ok (seed_bound _ _) ih hq adj

theorem test_iff (ok : graphs s = true) :
    test s r m = true ↔ Cross 0 (Arc r) (dims s) (pixels s m) := by
  rw [test,bne_iff_ne,at_right,Cross]
  simp_rw [reach_iff ok]

end Diffraction.Atlas
