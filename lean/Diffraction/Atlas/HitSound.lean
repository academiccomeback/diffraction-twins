import Diffraction.Atlas.HitReceipts
import Diffraction.Atlas.TrivialSix
import Diffraction.Atlas.TwoRadii

set_option autoImplicit false
noncomputable section
namespace Diffraction.Atlas
open Finset Routing

open Enumeration Enumeration.Manifest Enumeration.Grid


/-! Interpret the certificates as statements about the actual edited
coordinate sets. Each source may independently change any occupied or
empty cell, including contacts. -/

structure Hit (x : Entry) (p : Pair) : Prop where
  left : p.1 < 2^x.s.volume
  right : p.2 < 2^x.s.volume
  matchPower : Optical x (radius x.id) (pixels x.s p.1) (pixels x.s p.2)
  editA : distance x.A (pixels x.s p.1) = radius x.id
  editB : distance x.B (pixels x.s p.2) = radius x.id

structure Summary (x : Entry) : Prop where
  possible : radius x.id = 3 ∨ radius x.id = 4 ∨ radius x.id = 6
  exists_hit : (hits x.id).isEmpty = false
  distinct : (hits x.id).Nodup
  valid : ∀ p ∈ hits x.id, Hit x p
  count : ((hits x.id).filter (accepted x)).length = retained x.id
  exceptions : retained x.id = 0 ↔ x.id = 82 ∨ x.id = 146

variable {x : Entry} {p : Pair} {P Q : Routing.Mask Axis}

theorem summary (h : x ∈ entries) : Summary x := by
  have t := List.all_eq_true.mp checked_returns x h
  simp only [claims,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,
    Bool.not_eq_true'] at t
  obtain ⟨⟨⟨⟨⟨⟨v,r⟩,l⟩,d⟩,e⟩,n⟩,o⟩ := t
  have z : 0 < radius x.id := by omega
  refine ⟨by tauto,l,inOrder_nodup d,?_,n,?_⟩
  · intro p hp
    have ok := List.all_eq_true.mp e p hp
    simp only [firstTest,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨sa,sb⟩,eq⟩,a⟩,b⟩ := ok
    rw [← distance_eq] at a b
    refine ⟨sa.trans_lt (board_small _),sb.trans_lt (board_small _),
      ⟨inside _ _,inside _ _,(power_iff v).mp eq,.inl ?_,a.le,b.le⟩,a,b⟩
    intro bad
    rw [bad,Entry.A,distance] at a
    simp at a
    omega
  rw [← beq_iff_eq,o,Bool.or_eq_true,beq_iff_eq,beq_iff_eq]

theorem retained_iff (h : x ∈ entries) (hp : p ∈ hits x.id) :
    p ∈ (hits x.id).filter (accepted x) ↔
      Constrained x (radius x.id) (pixels x.s p.1) (pixels x.s p.2) := by
  rw [List.mem_filter,and_iff_right hp,accepted,keeps_iff (graph_of_member h),
    Constrained,and_iff_right ((summary h).valid p hp).matchPower]

theorem copies_iff (h : x ∈ entries) (r : radius x.id = 6) (hp : p ∈ hits x.id) :
    p ∈ copies x ↔ TrivialPair (pixels x.s p.1) (pixels x.s p.2) := by
  have hs : x ∈ six := List.mem_filter.mpr ⟨h,beq_iff_eq.mpr r⟩
  have e := List.all_eq_true.mp (List.all_eq_true.mp classify_six x hs) p hp
  have hit := (summary h).valid p hp
  rw [copies,List.mem_filter,and_iff_right hp]
  by_cases c : obvious x.s p = true
  · exact iff_of_true c (obvious_ok hit.left c)
  rw [classify,if_neg c] at e
  exact iff_of_false c (separated_ok hit.left hit.right e)

theorem copies_fail (h : x ∈ entries) (r : radius x.id = 6) (hp : p ∈ hits x.id)
    (t : TrivialPair (pixels x.s p.1) (pixels x.s p.2)) :
    ¬ (Cross 0 Face (dims x.s) (pixels x.s p.1) ∧
       ¬ Cross 0 Face (dims x.s) (pixels x.s p.2)) := by
  have hs : x ∈ six := List.mem_filter.mpr ⟨h,beq_iff_eq.mpr r⟩
  have e := List.all_eq_true.mp (List.all_eq_true.mp classify_six x hs) p hp
  have c := (List.mem_filter.mp ((copies_iff h r hp).mpr t)).2
  rw [classify,if_pos c] at e
  simp only [electrical,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,Bool.and_eq_true,
    test_iff (graph_of_member h)] at e
  exact e

theorem upper (h : x ∈ entries) :
    ∃ P Q, Optical x (radius x.id) P Q := by
  have z := summary h
  have t := z.exists_hit
  cases e : hits x.id with
  | nil => rw [e] at t;contradiction
  | cons p ps => exact ⟨_,_,(z.valid p (by rw [e];simp)).matchPower⟩

end Diffraction.Atlas
