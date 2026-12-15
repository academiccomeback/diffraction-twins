import Diffraction.Enumeration.Transport

/-! Quantitative properties of trimming. Losing a transverse layer costs
at least four units of volume. A spatial box trimmed down to a single
layer costs at least twice the volume of that layer. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Enumeration
open Manifest Grid Finset Routing
open Atlas (NeedsAxes)

def Planar (s : Shape) : Prop := min s.height s.depth = 1
def Spatial (s : Shape) : Prop := 2 ≤ min s.height s.depth

variable {s t : Shape} {A B C D : Routing.Mask Axis}

theorem Robust.extents (h : Robust 0 (dims s) A B) :
    4 ≤ s.width ∧ 1 ≤ s.height ∧ 1 ≤ s.depth := by
  have := h.width
  have := h.positive 1
  have := h.positive 2
  simp only [dims,xyz_x,xyz_y,xyz_z] at *
  omega

theorem Robust.volume_pos (h : Robust 0 (dims s) A B) : 1 ≤ s.volume := by
  obtain ⟨x,y,z⟩ := h.extents
  exact Nat.mul_pos (Nat.mul_pos (by omega) y) z

theorem Robust.kind (h : Robust 0 (dims s) A B) : Planar s ∨ Spatial s := by
  obtain ⟨_,y,z⟩ := h.extents
  unfold Planar Spatial
  omega

/-- C and D are a trimmed pair in the original axis order. -/
structure Reduction (s : Shape) (A B : Routing.Mask Axis)
    (t : Shape) (C D : Routing.Mask Axis) : Prop where
  robust : Robust 0 (dims t) C D
  joint : Joint (dims t) C D
  width : t.width = s.width
  height : t.height ≤ s.height
  depth : t.depth ≤ s.depth
  axes : ∀ k, NeedsAxes s A k → NeedsAxes t C k
  corner : gap 0 Corner (dims s) B ≤ gap 0 Corner (dims t) D
  unchanged : t = s → Joint (dims s) A B

theorem reduce_box (h : Robust 0 (dims s) A B) :
    ∃ t C D, Reduction s A B t C D := by
  obtain ⟨a,v,ax,vx,margins,r,j⟩ := h.trim
  let t := shape v
  let f := reframe (Equiv.refl Axis) a
  have move : (fun p : Point Axis => p - a) = (f : Point Axis → Point Axis) := rfl
  have eq : dims t = v := dims_shape (fun i => (r.positive i).le)
  rw [← eq,move] at r j
  rw [← eq] at vx margins
  have sub : Subbox s t (Equiv.refl Axis) a := by
    refine ⟨rfl,ax,Int.ofNat_inj.mp vx,?_⟩
    intro p hp
    apply mem_box.mpr
    intro i
    have := mem_box.mp hp i
    have := margins i
    rw [reframe_inv,Equiv.refl_symm,Equiv.refl_apply]
    omega
  refine ⟨t,A.image f,B.image f,r,j,sub.width,?_,?_,fun _ => sub.axes,sub.corner h r,?_⟩
  · have := margins 1
    simp only [dims,xyz_y] at this
    omega
  · have := margins 2
    simp only [dims,xyz_z] at this
    omega
  · intro same
    rw [same] at margins j
    have az : a = 0 := by
      funext i
      have := margins i
      change a i = 0
      omega
    have id' : (f : Point Axis → Point Axis) = id := by
      funext p i
      simp [f,reframe_apply,az]
    rwa [id',image_id,image_id] at j

namespace Reduction
variable (u : Reduction s A B t C D)
include u

theorem floor_le : min t.height t.depth ≤ min s.height s.depth :=
  min_le_min u.height u.depth

theorem volume_le : t.volume ≤ s.volume := by
  rw [Shape.volume,Shape.volume,u.width]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ u.height) u.depth

theorem no_padding : Joint (dims s) A B ∨ t.volume + 4 ≤ s.volume := by
  by_cases e : t = s
  · exact .inl (u.unchanged e)
  right
  have strict : t.height*t.depth < s.height*s.depth := by
    obtain ⟨_,y,z⟩ := u.robust.extents
    rcases u.height.eq_or_lt with h|h
    · have l : t.depth < s.depth := u.depth.lt_of_ne fun g =>
        e (by cases t; cases s; exact Shape.mk.injEq _ _ _ _ _ _ |>.mpr ⟨u.width,h,g⟩)
      exact Nat.mul_lt_mul_of_le_of_lt h.le l (by omega)
    exact (Nat.mul_lt_mul_of_pos_right h z).trans_le (Nat.mul_le_mul_left _ u.depth)
  have step := Nat.mul_le_mul_left t.width strict
  rw [Nat.mul_succ] at step
  have n := u.robust.extents.1
  rw [Shape.volume,Shape.volume,← u.width,mul_assoc,mul_assoc]
  omega

theorem collapsed (old : Spatial s) (new : Planar t) : 2 * t.volume ≤ s.volume := by
  have e : 2 * (t.height * t.depth) ≤ s.height * s.depth := by
    have y := u.height
    have z := u.depth
    unfold Spatial at old
    unfold Planar at new
    by_cases hy : t.height = 1
    · rw [hy,one_mul]
      exact Nat.mul_le_mul (by omega) z
    have hz : t.depth = 1 := by omega
    rw [hz,mul_one,Nat.mul_comm]
    exact Nat.mul_le_mul y (by omega)
  rw [Shape.volume,Shape.volume,u.width,mul_assoc s.width,mul_assoc s.width,
    mul_left_comm]
  exact Nat.mul_le_mul_left _ e

end Reduction
end Diffraction.Enumeration

