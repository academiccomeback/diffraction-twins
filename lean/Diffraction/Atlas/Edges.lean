import Diffraction.Atlas.Cost
import Diffraction.Atlas.Numbers

set_option autoImplicit false
noncomputable section
namespace Diffraction.Atlas
open Finset Routing

open Enumeration Enumeration.Manifest Enumeration.Grid


/-! Face membership, alignment of the two electrodes and tightness of
the union of the two masks. These statements also apply after an edit. -/
variable {s : Shape} {p : Point Axis} {m b e : ℕ}

theorem board_small (s : Shape) : board s < 2^s.volume := by
  rw [board,bit_eq]
  exact Nat.sub_lt (by positivity) (by decide)

theorem board_bits : p ∈ pixels s (board s) ↔ p ∈ box (dims s) := by
  rw [mem_pixels,board,bit_eq,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  exact ⟨And.left,fun h => ⟨h,pos_lt h⟩⟩

theorem mem_remove : p ∈ pixels s (m &&& (board s ^^^ e)) ↔
    p ∈ pixels s m ∧ p ∉ pixels s e := by
  rw [in_and,in_xor,board_bits]
  exact ⟨fun h => ⟨h.1,h.2.elim And.right (fun z => (z.1 (inside _ _ h.1)).elim)⟩,
    fun h => ⟨h.1,.inl ⟨inside _ _ h.1,h.2⟩⟩⟩

theorem agree_iff (a : e < 2^s.volume) :
    (m &&& e) = 0 ↔ ∀ p ∈ pixels s e, p ∉ pixels s m := by
  apply not_iff_not.mp
  change (m &&& e) ≠ 0 ↔ _
  rw [common_bit]
  push Not
  constructor
  · rintro ⟨i,u,v⟩
    exact ⟨_,(voxel_pixels (small a v)).mpr v,(voxel_pixels (small a v)).mpr u⟩
  rintro ⟨p,u,v⟩
  exact ⟨_,(mem_pixels.mp v).2,(mem_pixels.mp u).2⟩

theorem sameEnds_iff : sameEnds s m b = true ↔ Match 0 (dims s) (pixels s m) (pixels s b) := by
  rw [sameEnds,beq_iff_eq,agree_iff (s:=s) (e:=loX s ||| hiX s) (Nat.or_lt_two_pow marks_small marks_small)]
  simp only [in_or,left_iff,right_iff,in_xor,Match]
  constructor
  · intro h p he
    have m' : p ∈ pixels s m → p ∈ box (dims s) := fun u => inside _ _ u
    have b' : p ∈ pixels s b → p ∈ box (dims s) := fun u => inside _ _ u
    specialize h p
    tauto
  intro h p g
  have := h p (g.imp And.right And.right)
  tauto

theorem endsY : (p ∈ pixels s (loY s) ↔ p ∈ box (dims s) ∧ p 1 = 0) ∧
    (p ∈ pixels s (hiY s) ↔ p ∈ box (dims s) ∧ p 1 + 1 = dims s 1) := by
  constructor <;> rw [mem_pixels] <;> refine and_congr_right fun hp => ?_
  · have e := congrFun (voxel_pos hp) 1
    rw [loY,marks_iff,and_iff_right (pos_lt hp),beq_iff_eq]
    rw [voxel,xyz_y] at e
    omega
  · have e := congrFun (voxel_pos hp) 1
    rw [hiY,marks_iff,and_iff_right (pos_lt hp),beq_iff_eq,dims,xyz_y]
    rw [voxel,xyz_y] at e
    omega

theorem endsZ : (p ∈ pixels s (loZ s) ↔ p ∈ box (dims s) ∧ p 2 = 0) ∧
    (p ∈ pixels s (hiZ s) ↔ p ∈ box (dims s) ∧ p 2 + 1 = dims s 2) := by
  constructor <;> rw [mem_pixels] <;> refine and_congr_right fun hp => ?_
  · have e := congrFun (voxel_pos hp) 2
    rw [loZ,marks_iff,and_iff_right (pos_lt hp),beq_iff_eq]
    rw [voxel,xyz_z] at e
    omega
  · have e := congrFun (voxel_pos hp) 2
    rw [hiZ,marks_iff,and_iff_right (pos_lt hp),beq_iff_eq,dims,xyz_z]
    rw [voxel,xyz_z] at e
    omega

theorem joint_ok (h : tight s (m ||| b) = true) :
    Joint (dims s) (pixels s m) (pixels s b) := by
  have on {e : ℕ} (l : e < 2^s.volume) {P : Point Axis → Prop}
      (f : ∀ q, q ∈ pixels s e ↔ q ∈ box (dims s) ∧ P q)
      (n : (m ||| b) &&& e ≠ 0) : ∃ q ∈ pixels s m ∪ pixels s b, P q := by
    obtain ⟨i,x,y⟩ := common_bit.mp n
    have hi := small l y
    exact ⟨_,mem_union.mpr (in_or.mp ((voxel_pixels hi).mpr x)),((f _).mp ((voxel_pixels hi).mpr y)).2⟩
  simp only [tight,List.all_cons,Bool.and_eq_true,List.all_nil,bne_iff_ne,and_true] at h
  obtain ⟨x,X,y,Y,z,Z⟩ := h
  intro i
  rcases Grid.axes i with rfl|rfl|rfl
  · exact ⟨on marks_small (fun _ => left_iff) x,on marks_small (fun _ => right_iff) X⟩
  · exact ⟨on marks_small (fun _ => endsY.1) y,on marks_small (fun _ => endsY.2) Y⟩
  · exact ⟨on marks_small (fun _ => endsZ.1) z,on marks_small (fun _ => endsZ.2) Z⟩

end Diffraction.Atlas
