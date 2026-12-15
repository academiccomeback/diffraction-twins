import Diffraction.Atlas.Linear

set_option autoImplicit false
noncomputable section
namespace Diffraction.Atlas
open Finset Routing

open Enumeration Enumeration.Manifest Enumeration.Grid


/-! The adjacency used for the two slice tests is the face graph with
the unused transverse direction removed. There is no periodic edge. -/

def Arc (r : Rule) (p q : Point Axis) : Prop :=
  match r with
  | .face => Face p q
  | .xy => Face p q ∧ p 2 = q 2
  | .xz => Face p q ∧ p 1 = q 1
  | .corner => Corner p q

variable {s : Shape} {r : Rule} {p q : Point Axis} {m : ℕ}

theorem coords_eq (p q : Point Axis) :
    p = q ↔ p 0 = q 0 ∧ p 1 = q 1 ∧ p 2 = q 2 := by
  constructor
  · rintro rfl; exact ⟨rfl,rfl,rfl⟩
  rintro ⟨a,b,c⟩
  funext i
  rcases Grid.axes i with rfl|rfl|rfl <;> assumption

theorem face_eq (p q : Point Axis) : Face p q ↔
    ((p 0 + 1 = q 0 ∨ q 0 + 1 = p 0) ∧ p 1 = q 1 ∧ p 2 = q 2) ∨
    ((p 1 + 1 = q 1 ∨ q 1 + 1 = p 1) ∧ p 0 = q 0 ∧ p 2 = q 2) ∨
    ((p 2 + 1 = q 2 ∨ q 2 + 1 = p 2) ∧ p 0 = q 0 ∧ p 1 = q 1) := by
  constructor
  · rintro ⟨i,h,e⟩
    rcases Grid.axes i with rfl|rfl|rfl
    · exact .inl ⟨by omega,(e 1 (by decide)).symm,(e 2 (by decide)).symm⟩
    · exact .inr (.inl ⟨by omega,(e 0 (by decide)).symm,(e 2 (by decide)).symm⟩)
    · exact .inr (.inr ⟨by omega,(e 0 (by decide)).symm,(e 1 (by decide)).symm⟩)
  rintro (⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)
  · refine ⟨0,by omega,?_⟩
    intro i hi
    rcases Grid.axes i with rfl|rfl|rfl <;> first | contradiction | exact b.symm | exact c.symm
  · refine ⟨1,by omega,?_⟩
    intro i hi
    rcases Grid.axes i with rfl|rfl|rfl <;> first | contradiction | exact b.symm | exact c.symm
  · refine ⟨2,by omega,?_⟩
    intro i hi
    rcases Grid.axes i with rfl|rfl|rfl <;> first | contradiction | exact b.symm | exact c.symm

theorem corner_eq (p q : Point Axis) : (p = q ∨ Corner p q) ↔
    (p 0 ≤ q 0+1 ∧ q 0 ≤ p 0+1) ∧
    (p 1 ≤ q 1+1 ∧ q 1 ≤ p 1+1) ∧
    (p 2 ≤ q 2+1 ∧ q 2 ≤ p 2+1) := by
  constructor
  · rintro (rfl|⟨_,e⟩)
    · omega
    exact ⟨e 0,e 1,e 2⟩
  rintro ⟨a,b,c⟩
  by_cases e : p = q
  · exact .inl e
  refine .inr ⟨e,fun i => ?_⟩
  rcases Grid.axes i with rfl|rfl|rfl <;> assumption

theorem neighbor_iff (s : Shape) (r : Rule) (i j : ℕ) :
    neighbor s r i j = true ↔ voxel s i = voxel s j ∨ Arc r (voxel s i) (voxel s j) := by
  cases r
  · simp only [neighbor,decide_eq_true_eq,Arc,face_eq,coords_eq,voxel,xyz_x,xyz_y,xyz_z]
    unfold dist
    omega
  · simp only [neighbor,decide_eq_true_eq,Arc,face_eq,coords_eq,voxel,xyz_x,xyz_y,xyz_z]
    unfold dist
    omega
  · simp only [neighbor,decide_eq_true_eq,Arc,face_eq,coords_eq,voxel,xyz_x,xyz_y,xyz_z]
    unfold dist
    omega
  · rw [Arc,corner_eq]
    simp only [neighbor,decide_eq_true_eq,voxel,xyz_x,xyz_y,xyz_z]
    unfold dist
    omega

theorem mem_grow (ok : graphs s = true) (e : m < 2^s.volume) (hq : q ∈ box (dims s)) :
    q ∈ pixels s (grow s r m) ↔ ∃ p ∈ pixels s m, p = q ∨ Arc r p q := by
  rw [lit hq,grow_iff ok e,and_iff_right (pos_lt hq)]
  constructor
  · rintro ⟨i,hi,a,b⟩
    rw [neighbor_iff,voxel_pos hq] at b
    exact ⟨_,(voxel_pixels hi).mpr a,b⟩
  rintro ⟨p,hp,a⟩
  have h := inside _ _ hp
  refine ⟨_,pos_lt h,(lit h).mp hp,?_⟩
  rwa [neighbor_iff,voxel_pos h,voxel_pos hq]

theorem left_iff : p ∈ pixels s (loX s) ↔ p ∈ box (dims s) ∧ p 0 = 0 := by
  rw [mem_pixels]
  refine and_congr_right fun hp => ?_
  have e := congrFun (voxel_pos hp) 0
  rw [loX,marks_iff,and_iff_right (pos_lt hp),beq_iff_eq]
  rw [voxel,xyz_x] at e
  omega

theorem right_iff : p ∈ pixels s (hiX s) ↔ p ∈ box (dims s) ∧ p 0 + 1 = dims s 0 := by
  rw [mem_pixels]
  refine and_congr_right fun hp => ?_
  have e := congrFun (voxel_pos hp) 0
  rw [hiX,marks_iff,and_iff_right (pos_lt hp),beq_iff_eq,dims,xyz_x]
  rw [voxel,xyz_x] at e
  omega

theorem at_right : (m &&& hiX s) ≠ 0 ↔ ∃ p ∈ pixels s m, p 0 + 1 = dims s 0 := by
  rw [common_bit]
  constructor
  · rintro ⟨i,a,b⟩
    have h := small (show hiX s < 2^s.volume from marks_small) b
    exact ⟨voxel s i,(voxel_pixels h).mpr a,(right_iff.mp ((voxel_pixels h).mpr b)).2⟩
  rintro ⟨p,hp,eq⟩
  have h := inside _ _ hp
  exact ⟨_,(lit h).mp hp,(lit h).mp (right_iff.mpr ⟨h,eq⟩)⟩

end Diffraction.Atlas
