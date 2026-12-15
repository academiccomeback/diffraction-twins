import Diffraction.Atlas.Orbit
import Diffraction.Atlas.Census

set_option autoImplicit false
noncomputable section
namespace Diffraction.Atlas
open Finset Routing

open Enumeration Enumeration.Manifest Enumeration.Grid


/-! Lower bounds on the listed pairs, including all 1,906 orientations.
These implications take membership in the explicit table as their premise. -/

def NeedsAxes (s : Shape) (A : Routing.Mask Axis) (k : ℕ) :=
  ¬ Budget s .xy A k ∧ ¬ Budget s .xz A k

structure Bounds (s : Shape) (A B : Routing.Mask Axis) : Prop where
  plane : s.depth = 1 → 54 ≤ s.volume
  spatial : 2 ≤ s.depth → 60 ≤ s.volume
  pristine : 2 ≤ s.depth → NeedsAxes s A 0 → 64 ≤ s.volume
  allAxes : 2 ≤ s.depth → NeedsAxes s A 1 → 70 ≤ s.volume
  corners : 2 ≤ s.depth → 2 ≤ gap 0 Corner (dims s) B → 72 ≤ s.volume

variable {s : Shape} {A B : Routing.Mask Axis} {a b k : ℕ} {x : Entry}

theorem loaded (h : (a,b) ∈ atlas s) : s ∈ shapes := by
  by_contra bad
  rw [atlas_else bad] at h
  contradiction

theorem positive_shape (h : s ∈ shapes) : positive s = true :=
  List.all_eq_true.mp (show shapes.all positive = true by decide +kernel) _ h

theorem listed (e : (a,b) ∈ atlas s) : Bounds s (pixels s a) (pixels s b) := by
  have hs := loaded e
  have g := List.all_eq_true.mp checked_shapes s hs
  have h := List.all_eq_true.mp (List.all_eq_true.mp restrictions s hs) _ e
  by_cases hz : s.depth = 1
  · simp only [limits,hz,beq_self_eq_true,↓reduceIte,decide_eq_true_eq] at h
    exact ⟨fun _ => h.1,fun _ => by omega,fun _ => by omega,fun _ => by omega,fun _ => by omega⟩
  simp only [limits,beq_iff_eq,hz,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq,
    Bool.or_eq_true,test_iff g,can_iff g] at h
  obtain ⟨⟨⟨⟨n,_⟩,v⟩,w⟩,z⟩ := h
  refine ⟨fun b => (hz b).elim,fun _ => n,?_,?_,?_⟩
  · rintro _ ⟨y,t⟩
    rcases v with (v|v)|v
    · exact v
    · exact (y (budget_zero.mpr v)).elim
    exact (t (budget_zero.mpr v)).elim
  · rintro _ ⟨y,t⟩
    rcases w with (v|v)|v
    · exact v
    · exact (y v).elim
    exact (t v).elim
  · intro _ high
    rcases z with n|u
    · exact n
    have v := (budget_gap (r:=.corner) (positive_shape hs) (inside s b)
      (fun h => face_corner h)).mp (show Budget s .corner (pixels s b) 1 from u)
    change gap 0 Corner (dims s) (pixels s b) ≤ 1 at v
    omega

theorem bounds (ha : A ⊆ box (dims s)) (hb : B ⊆ box (dims s))
    (e : (encode s A,encode s B) ∈ atlas s) : Bounds s A B := by
  have v := listed e
  rwa [pixels_encode ha,pixels_encode hb] at v

theorem criteria (h : x ∈ entries) :
    NeedsAxes x.s x.A k ↔ k < x.xy ∧ k < x.xz := by
  have v := all_verified h
  constructor
  · rintro ⟨a,b⟩
    exact ⟨lt_of_not_ge (fun n => a (v.xy.1.monotone n)),lt_of_not_ge (fun n => b (v.xz.1.monotone n))⟩
  exact fun ⟨a,b⟩ => ⟨v.xy.2 k a,v.xz.2 k b⟩

theorem allAxes_meaning : NeedsAxes s A k ↔
    ∀ E ⊆ box (dims s), E.card ≤ k →
      (∀ z, ¬ Cross 0 Face (dims s) ((A ∪ E).filter (fun p => p 2 = z))) ∧
      (∀ y, ¬ Cross 0 Face (dims s) ((A ∪ E).filter (fun p => p 1 = y))) := by
  constructor
  · rintro ⟨u,v⟩ E he n
    exact ⟨fun z p => u ⟨E,he,n,(slice_iff 2 _).mpr ⟨z,p⟩⟩,
      fun y p => v ⟨E,he,n,(slice_iff 1 _).mpr ⟨y,p⟩⟩⟩
  intro h
  constructor
  · rintro ⟨E,he,n,path⟩
    obtain ⟨z,t⟩ := (slice_iff (s:=s) 2 _).mp path
    exact (h E he n).1 z t
  rintro ⟨E,he,n,path⟩
  obtain ⟨y,t⟩ := (slice_iff (s:=s) 1 _).mp path
  exact (h E he n).2 y t

end Diffraction.Atlas
