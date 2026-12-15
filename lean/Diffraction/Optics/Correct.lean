import Diffraction.Optics.Smaller
import Diffraction.Atlas.Radii

set_option autoImplicit false
noncomputable section
namespace Diffraction.Optics
open Atlas
open Finset Routing

open Enumeration Enumeration.Manifest Enumeration.Grid


/-! Coordinate-level completeness for a verified two-layer row.
The test at a leaf reassembles the whole spatial mask and rules
out projected aliases. -/

variable {x : Entry} {P Q : Routing.Mask Axis} {u v : ℕ}

theorem source (h : x ∈ entries) (depth : x.s.depth = 2)
    (o : Optical x (radius x.id) P Q) :
    let n := area x.s
    let u := encode x.s P
    let v := encode x.s Q
    Feasible (problem x) (low n u) (high n u) (low n v) (high n v) := by
  have hx := all_verified h
  have a := encode_lt hx.robust.insideA
  have b := encode_lt hx.robust.insideB
  have p := encode_lt o.insideP
  have q := encode_lt o.insideQ
  rw [hx.codeA] at a
  rw [hx.codeB] at b
  rw [volume_two depth] at a b p q
  have first := o.first
  have second := o.second
  rw [encode_distance hx.robust.insideA o.insideP,hx.codeA,volume_two depth,
    ← wt,wt_split] at first
  rw [encode_distance hx.robust.insideB o.insideQ,hx.codeB,volume_two depth,
    ← wt,wt_split] at second
  exact ⟨low_small _ _,high_small a,low_small _ _,high_small b,low_small _ _,
    high_small p,low_small _ _,high_small q,first,second⟩

theorem confirmation (h : x ∈ entries) (v : x.s.volume < 128)
    (o : Optical x (radius x.id) P Q)
    (t : confirmed x (encode x.s P) (encode x.s Q) = true) :
    (encode x.s P, encode x.s Q) ∈ hits x.id := by
  have m := all_verified h
  have g := (power_iff v (m:=encode x.s P) (b:=encode x.s Q)).mpr
    (by rw [pixels_encode o.insideP,pixels_encode o.insideQ];exact o.same)
  simp only [confirmed,g,Bool.not_true,Bool.or_false,Bool.or_eq_true,
    Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at t
  rcases t with ⟨a,b⟩ | hit
  · have eq1 : P = x.A := by
      rw [← pixels_encode o.insideP,a,Entry.A]
    have eq2 : Q = x.B := by
      rw [← pixels_encode o.insideQ,b,Entry.B]
    exact (o.changed.elim (fun n => n eq1) (fun n => n eq2)).elim
  exact hit

theorem complete (h : x ∈ entries) (depth : x.s.depth = 2)
    (checks : Complete (problem x)) : Covers x := by
  intro P Q o
  have g : Homometric (pixels x.s (encode x.s P)) (pixels x.s (encode x.s Q)) := by
    rw [pixels_encode o.insideP,pixels_encode o.insideQ];exact o.same
  have views := two_views depth g (encode_lt o.insideP) (encode_lt o.insideQ)
  have t := finish_ok (source h depth o) views checks
  simp only [problem,join_layers] at t
  have c := List.all_eq_true.mp checked_entries _ h
  simp only [Entry.evidence,Bool.and_eq_true,decide_eq_true_eq] at c
  exact confirmation h (by tauto) o t

theorem at_row (h : x ∈ entries) {j : ℕ} (id : x.id = j) (lo : 1 ≤ j) (hi : j ≤ 262)
    (depth : (get j).s.depth = 2) (checks : Complete (atRow j)) : Covers x := by
  have eq := of_id h id lo hi
  rw [eq] at h ⊢
  intro P Q o
  exact complete h depth checks o

end Diffraction.Optics
