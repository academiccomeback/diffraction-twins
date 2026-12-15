import Diffraction.Atlas.Bits
import Diffraction.Atlas.Numbers

set_option autoImplicit false
noncomputable section
namespace Diffraction.Atlas
open Finset Routing

open Enumeration Enumeration.Manifest Enumeration.Grid


/-! The padded product in all dimensions, with x fastest. Pair counts
include zero lag and both signs. No periodic identification is used. -/
variable {s : Shape} {i j m : ℕ} {p q : Point Axis}

def origin (s : Shape) : Point Axis := fun a => dims s a - 1
def lag (s : Shape) (j : ℕ) := voxel (pad s) j - origin s
def shifted (s : Shape) (p q : Point Axis) := (p-q) + origin s

theorem in_pad (a : p ∈ box (dims s)) (b : q ∈ box (dims s)) :
    shifted s p q ∈ box (dims (pad s)) := by
  rw [coords] at a b ⊢
  simp only [shifted,Pi.add_apply,Pi.sub_apply,origin,dims,xyz_x,xyz_y,xyz_z,pad]
  omega

theorem addr_eq (a : p ∈ box (dims s)) (b : q ∈ box (dims s)) :
    place s false (pos s p) + place s true (pos s q) = pos (pad s) (shifted s p q) := by
  have x := congrFun (voxel_pos a) 0
  have y := congrFun (voxel_pos a) 1
  have z := congrFun (voxel_pos a) 2
  have X := congrFun (voxel_pos b) 0
  have Y := congrFun (voxel_pos b) 1
  have Z := congrFun (voxel_pos b) 2
  simp only [voxel,xyz_x,xyz_y,xyz_z] at x y z X Y Z
  obtain ⟨gx,gy,gz⟩ := coords.mp b
  have U : (shifted s p q 0).toNat = pos s p % s.width + (s.width-1-pos s q%s.width) := by
    simp only [shifted,origin,dims,xyz_x,Pi.add_apply,Pi.sub_apply]
    omega
  have V : (shifted s p q 1).toNat = pos s p/s.width % s.height +
      (s.height-1-pos s q/s.width%s.height) := by
    simp only [shifted,origin,dims,xyz_y,Pi.add_apply,Pi.sub_apply]
    omega
  have step {u v : ℕ} {x y : ℤ} (l : ℕ) (eq1 : (u:ℤ) = x) (eq2 : (v:ℤ) = y)
      (bnd : y < l) : (x-y+(l-1:ℤ)).toNat = u + (l-1-v) := by omega
  have W : (shifted s p q 2).toNat = pos s p/(s.width*s.height) +
      (s.depth-1-pos s q/(s.width*s.height)) := by
    simp only [shifted,origin,dims,xyz_z,Pi.add_apply,Pi.sub_apply]
    exact step _ z Z gz.2
  conv => rhs; rw [pos,U,V,W]
  simp only [place,Bool.false_eq_true,↓reduceIte]
  ring

theorem lag_pos (a : p ∈ box (dims s)) (b : q ∈ box (dims s)) (j : ℕ) :
    lag s j = p-q ↔ j = pos (pad s) (shifted s p q) := by
  rw [lag,sub_eq_iff_eq_add]
  constructor
  · intro e
    exact (pos_voxel _ _).symm.trans (congrArg (pos (pad s)) e)
  · rintro rfl
    exact voxel_pos (in_pad a b)

theorem total_sum (f : ℕ → ℕ) (n : ℕ) : total f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,sum_range_succ]

theorem pixels_sum (s : Shape) (m : ℕ) (f : ℕ → ℕ) :
    (∑ p ∈ pixels s m, f (pos s p)) =
      total (fun i => if m.testBit i then f i else 0) s.volume := by
  rw [pixels,sum_image,total_sum]
  · simp only [pos_voxel, sum_filter,bit_iff]
  intro a _ b _ eq
  simpa only [pos_voxel] using congrArg (pos s) eq

theorem mass_ok (s : Shape) (m : ℕ) : mass s.volume m = (pixels s m).card := by
  have h := pixels_sum s m (fun _ => 1)
  simp only [sum_const,smul_eq_mul,mul_one] at h
  rw [mass,h,total_sum,total_sum]
  apply sum_congr rfl
  intro i _
  split
  · exact bit_iff.mpr (by assumption)
  · have e : (m >>> i) &&& 1 ≠ 1 := fun h => by apply ‹m.testBit i ≠ true› (bit_iff.mp h)
    have b := (Nat.and_le_right (n:=m >>> i) (m:=1))
    omega

theorem chunky (s : Shape) (back : Bool) (m : ℕ) :
    lump s back m = ∑ p ∈ pixels s m, 128^place s back (pos s p) := by
  rw [lump,← pixels_sum s m (fun i => bit (7*place s back i))]
  refine sum_congr rfl fun p _ => ?_
  rw [bit_eq,pow_mul]
  rfl

def histogram (s : Shape) (m j : ℕ) := correlation (pixels s m) (lag s j)
def number (s : Shape) (m n : ℕ) := ∑ i ∈ range n, histogram s m i * 128^i

theorem packed (s : Shape) (m : ℕ) : history s m = number s m (pad s).volume := by
  rw [history,chunky,chunky,Finset.sum_mul,number]
  simp_rw [Finset.mul_sum]
  rw [← sum_product']
  have h (j : ℕ) :
      histogram s m j * 128^j =
      ∑ e ∈ (pixels s m ×ˢ pixels s m), if lag s j = e.1-e.2 then 128^j else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul]
    rfl
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨a,b⟩ := mem_product.mp hx
  have u := inside _ _ a
  have v := inside _ _ b
  rw [← pow_add,addr_eq u v]
  simp only [lag_pos u v]
  simp [pos_lt (in_pad u v)]

end Diffraction.Atlas
