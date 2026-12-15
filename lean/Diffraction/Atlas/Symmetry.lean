import Diffraction.Atlas.Orient
import Diffraction.Atlas.Steps

set_option autoImplicit false
noncomputable section
namespace Diffraction.Atlas
open Finset Routing

open Enumeration Enumeration.Manifest Enumeration.Grid


/-! The integer position permutation really is a simultaneous choice of
coordinate reflections and a possible swap of equal transverse extents. -/

def flipAt (length : ℤ) (f : Bool) (x : ℤ) := if f then length-1-x else x

def transform (s : Shape) (g : ℕ) (p : Point Axis) : Point Axis :=
  let u := flipAt s.width (g.testBit 2) (p 0)
  let v := flipAt s.height (g.testBit 1) (p 1)
  let w := flipAt s.depth (g.testBit 0) (p 2)
  if g.testBit 3 then xyz u w v else xyz u v w

def flags (x y z t : Bool) := 4*x.toNat + 2*y.toNat + z.toNat + 8*t.toNat

theorem flags_ok (s : Shape) (x y z t : Bool) (e : t → s.height = s.depth) :
    flags x y z t < sym s ∧ (flags x y z t).testBit 2 = x ∧
    (flags x y z t).testBit 1 = y ∧ (flags x y z t).testBit 0 = z ∧
    (flags x y z t).testBit 3 = t := by
  cases t
  · cases x <;> cases y <;> cases z <;> rw [sym] <;> split <;> decide
  · rw [sym,if_pos (e rfl)]
    cases x <;> cases y <;> cases z <;> decide

variable {s : Shape} {p : Point Axis} {g i a : ℕ}

theorem transform_mem (hg : g < sym s) (h : p ∈ box (dims s)) :
    transform s g p ∈ box (dims s) := by
  have helper {n u : ℤ} (e : 0 ≤ u ∧ u < n) (b : Bool) :
      0 ≤ flipAt n b u ∧ flipAt n b u < n := by unfold flipAt; split <;> omega
  obtain ⟨x,y,z⟩ := coords.mp h
  have X := helper x (g.testBit 2)
  have Y := helper y (g.testBit 1)
  have Z := helper z (g.testBit 0)
  have same : g.testBit 3 = true → s.height = s.depth := by
    intro e
    by_contra neq
    rw [sym,if_neg neq] at hg
    rw [Nat.testBit_lt_two_pow (show g < 2^3 by omega)] at e
    contradiction
  by_cases ht : g.testBit 3 = true
  · have := same ht
    rw [coords]
    simp only [transform,ht,↓reduceIte,xyz_x,xyz_y,xyz_z]
    omega
  rw [coords]
  simp only [transform,ht]
  exact ⟨X,Y,Z⟩

theorem offset_eq {u n : ℕ} (h : (u:ℤ) < n) (f : Bool) :
    offset n f u = (flipAt n f u).toNat := by
  cases f <;> simp only [offset,flipAt,Bool.false_eq_true,↓reduceIte] <;> omega

theorem pos_permute (h : i < s.volume) :
    permute s g i = pos s (transform s g (voxel s i)) := by
  have ⟨a,b,c⟩ := coords.mp (voxel_mem h)
  simp only [voxel,xyz_x,xyz_y,xyz_z] at a b c
  simp only [permute,offset_eq a.2,offset_eq b.2,offset_eq c.2,transform,voxel,xyz_x,xyz_y,xyz_z]
  split <;> simp [pos]

theorem change_iff (hg : g < sym s) (h : p ∈ box (dims s)) :
    p ∈ pixels s (change s g a) ↔ transform s g p ∈ pixels s a := by
  rw [lit h,change,marks_iff,and_iff_right (pos_lt h),pos_permute (pos_lt h),
    voxel_pos h,lit (transform_mem hg h)]

theorem transform_zero (s : Shape) (p : Point Axis) : transform s 0 p = p := by
  rw [coords_eq]
  simp [transform,flipAt]

theorem change_zero (s : Shape) (h : a < 2^s.volume) : change s 0 a = a := by
  apply pixels_inj (s:=s) (m:=change s 0 a) marks_small h
  ext p
  by_cases hp : p ∈ box (dims s)
  · rw [change_iff (g:=0) (by rw [sym];split <;> decide) hp,transform_zero]
  · exact iff_of_false (fun e => hp (inside _ _ e)) (fun e => hp (inside _ _ e))

end Diffraction.Atlas
