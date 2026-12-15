import Diffraction.Atlas.HitSound

set_option autoImplicit false
noncomputable section
namespace Diffraction.Atlas
open Finset Routing

open Enumeration Enumeration.Manifest Enumeration.Grid


/-! Completeness means a statement about every pair of coordinate sets,
not enumeration of an externally supplied list alone. -/

def Covers (x : Entry) := ∀ {P Q}, Optical x (radius x.id) P Q →
  (encode x.s P,encode x.s Q) ∈ hits x.id

def target (j : ℕ) := if j = 82 then 9 else if j = 146 then 10 else radius j

variable {x : Entry} {P Q : Routing.Mask Axis}

theorem exact_edits (h : x ∈ entries) (c : Covers x)
    (o : Optical x (radius x.id) P Q) :
    distance x.A P = radius x.id ∧ distance x.B Q = radius x.id := by
  have v := (summary h).valid _ (c o)
  have eq := And.intro v.editA v.editB
  simpa only [pixels_encode o.insideP,pixels_encode o.insideQ] using eq

theorem optical_radius (h : x ∈ entries) (c : Covers x) : OpticalRadius x (radius x.id) := by
  refine ⟨upper h,?_⟩
  intro j lt P Q o
  have eq := (exact_edits h c (o.weaken lt.le)).1
  exact lt.not_ge (eq ▸ o.first)

theorem retains (h : x ∈ entries) (e : x.id ≠ 82) (f : x.id ≠ 146) :
    ∃ P Q, Constrained x (radius x.id) P Q := by
  have t := summary h
  have nz : retained x.id ≠ 0 := fun z => (t.exceptions.mp z).elim e f
  rw [← t.count] at nz
  obtain ⟨p,hp⟩ := List.length_pos_iff_exists_mem.mp (Nat.pos_of_ne_zero nz)
  exact ⟨_,_,(retained_iff h (List.mem_filter.mp hp).1).mp hp⟩

theorem first_choice (h : x ∈ entries) (c : Covers x) (e : x.id ≠ 82) (f : x.id ≠ 146) :
    ConstrainedRadius x (radius x.id) :=
  ⟨retains h e f,fun j lt P Q o => (optical_radius h c).2 j lt P Q o.1⟩

theorem full_result (h : x ∈ entries) (c : Covers x)
    (e : NoReturn (get 82) 8) (f : NoReturn (get 146) 9) :
    ConstrainedRadius x (target x.id) := by
  unfold target
  split
  · rw [of_id h (by assumption : x.id = 82) (by decide) (by decide)]
    exact lower_bound e ⟨_,_,nine⟩
  split
  · rw [of_id h (by assumption : x.id = 146) (by decide) (by decide)]
    exact lower_bound f ⟨_,_,ten⟩
  exact first_choice h c (by assumption) (by assumption)

def breakdown (k : ℕ) :=
  let r := entries.filter (fun x => radius x.id == k)
  (r.length, (r.map (fun x => (hits x.id).length)).sum,
   (r.map (fun x => retained x.id)).sum, (r.filter (fun x => retained x.id != 0)).length)

def withRadius (k : ℕ) := (entries.filter fun x => target x.id == k).length

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem optical_counts : [3,4,6].map breakdown =
    [(241,3480,3118,241),(16,215,112,16),(5,951,6,3)] := by decide +kernel

theorem constrained_counts : [3,4,6,9,10].map withRadius = [241,16,3,1,1] := by
  decide +kernel

end Diffraction.Atlas
