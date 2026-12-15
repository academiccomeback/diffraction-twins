import Diffraction.Atlas.Interpret

set_option autoImplicit false
noncomputable section
namespace Diffraction.Atlas
open Finset Routing

open Enumeration Enumeration.Manifest Enumeration.Grid


/-! Additional counts in the independent alignment calculation. The
two targets have different transverse dimensions, so all possible
tight subboxes must be included. The lower bounds themselves were
proved in the original coordinates, without this auxiliary search. -/

namespace Nearby

def subboxes := (grid 7 (fun _ => 7) (fun _ _ => 4)).filter fun s =>
  decide (s.width = 6 ∧ 2 ≤ s.height ∧ 1 ≤ s.depth ∧
    s.depth ≤ s.height ∧ s.height * s.depth ≤ 12)

theorem fits (s : Shape) : s ∈ subboxes ↔
    s.width = 6 ∧ 2 ≤ s.height ∧ 1 ≤ s.depth ∧ s.depth ≤ s.height ∧
    ((s.height ≤ 4 ∧ s.depth ≤ 3) ∨ (s.height ≤ 6 ∧ s.depth ≤ 2)) := by
  rw [subboxes,List.mem_filter,mem_grid,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨_,h,d⟩,e,a,b,c,v⟩
    refine ⟨e,a,b,c,?_⟩
    by_cases i : s.depth = 3
    · rw [i] at v
      omega
    omega
  rintro ⟨e,a,b,c,t⟩
  exact ⟨⟨by omega,by omega,by omega⟩,e,a,b,c,t.elim
    (fun z => Nat.mul_le_mul z.1 z.2) (fun z => Nat.mul_le_mul z.1 z.2)⟩

theorem once : subboxes.Nodup := (nodup_grid _ _ _).filter _

def singles := (subboxes.map fun s => (Manifest.axes s).length).sum
def mixed := (subboxes.map fun s => (factors s).length).sum

set_option maxRecDepth 32768 in
theorem schedule : (subboxes.length,singles,mixed,singles+mixed) = (12,19,189,208) := by
  decide +kernel

theorem overlap (A P : Routing.Mask Axis) :
    distance A P = A.card + P.card - 2*(A ∩ P).card := by
  have left := card_sdiff_add_card_inter A P
  have right := card_sdiff_add_card_inter P A
  rw [inter_comm P] at right
  have dis : Disjoint (A \ P) (P \ A) := by
    exact disjoint_left.mpr fun _ u v => (mem_sdiff.mp u).2 (mem_sdiff.mp v).1
  rw [distance,card_union_of_disjoint dis]
  omega

theorem wire_pos {w : Point Axis} {P : Routing.Mask Axis} (h : Cross 0 Face w P) :
    1 ≤ wire 0 w P := by
  obtain ⟨E,_,eq,cut⟩ := wire_spec 0 w P
  by_contra! n
  have emp : E = ∅ := card_eq_zero.mp (by omega)
  exact cut (by simpa only [emp,sdiff_empty] using h)

theorem contact_and_seam {w : Point Axis} {P : Routing.Mask Axis}
    (h : Cross 0 Face w P) :
    (∀ k : ℤ, 0 ≤ k → k < w 0 → 1 ≤ (P.filter (fun p => p 0 = k)).card) ∧
    (∀ k : ℤ, 0 ≤ k → k+1 < w 0 → 1 ≤ ((bonds 0 P).filter (fun p => p 0 = k)).card) :=
  ⟨fun _ l u => (wire_pos h).trans (column_bound l u P),
   fun _ l u => (wire_pos h).trans (seam_bound l u P)⟩

theorem no_line {s : Shape} {P Q : Routing.Mask Axis}
    (h : s.height = 1) (d : s.depth = 1)
    (p : P ⊆ box (dims s)) (q : Q ⊆ box (dims s))
    (eq : Homometric P Q) (live : Cross 0 Face (dims s) P) : P = Q := by
  have n := wire_population 0 (dims s) P
  have v := Nat.mul_le_mul_left s.width (wire_pos live)
  rw [Nat.mul_one] at v
  simp only [dims,xyz_x,Int.toNat_natCast] at n
  have m : (box (dims s)).card ≤ P.card := by
    rw [box_size,Shape.volume,h,d,mul_one,mul_one]
    exact v.trans n
  exact (eq_of_subset_of_card_le p m).trans
      (eq_of_subset_of_card_le q (m.trans (population eq).le)).symm

end Nearby

end Diffraction.Atlas
