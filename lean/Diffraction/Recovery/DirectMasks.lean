import Diffraction.Recovery.LaurentWidth
import Diffraction.Concrete
import Diffraction.Family.Masks

/-!
# The two explicit factor pairs on page 3

The polynomial coefficients are tied to the packed site integers in the
finite witnesses. Exponents use the physical column and row coordinates.
-/

set_option autoImplicit false
noncomputable section
namespace Diffraction.Direct
open AddMonoidAlgebra Finset General

def pos (w n : ℕ) : ℤ × ℤ := (↑(n%w),↑(n/w))

def marks (w h m : ℕ) : List (ℤ × ℤ) :=
  ((List.range (w*h)).filter m.testBit).map (pos w)

def image (w h m : ℕ) : XY :=
  ((marks w h m).map fun p => dot p.1 p.2 1).sum

theorem pos_injective (w : ℕ) : Function.Injective (pos w) := by
  intro i j he
  simp only [pos,Prod.mk.injEq,Nat.cast_inj] at he
  rw [← Nat.div_add_mod i w,← Nat.div_add_mod j w,he.1,he.2]

theorem image_at (w h m : ℕ) (x y : ℤ) :
    atXY (image w h m) x y = if (x,y) ∈ marks w h m then 1 else 0 :=
  at_of_list _ (List.Nodup.map (pos_injective w) (List.nodup_range.filter _)) _ _

theorem image_bits (w h m : ℕ) : Binary (image w h m) := by
  intro x y
  rw [image_at]
  split <;> simp

theorem image_box {w : ℕ} (hw : 0 < w) (h m : ℕ) : InBox w h (image w h m) := by
  intro x y he
  simp only [image_at,ne_eq,ite_eq_right_iff,one_ne_zero,imp_false,not_not] at he
  obtain ⟨i,hi,hi'⟩ := List.mem_map.mp he
  obtain ⟨hx,hy⟩ := Prod.mk.inj hi'
  have ih := List.mem_range.mp (List.mem_filter.mp hi).1
  rw [Nat.mul_comm] at ih
  have iy := (Nat.div_lt_iff_lt_mul hw).mpr ih
  have ix := Nat.mod_lt i hw
  change ((i%w:ℕ):ℤ) = x at hx
  change ((i/w:ℕ):ℤ) = y at hy
  rw [← hx,← hy]
  exact ⟨by positivity,by exact_mod_cast ix,by positivity,by exact_mod_cast iy⟩

theorem image_site (w h m x y : ℕ) (hx : x < w) (hy : y < h) :
    atXY (image w h m) x y = if m.testBit (y*w+x) then 1 else 0 := by
  have hw : 0 < w := by omega
  have hp : pos w (y*w+x) = (↑x,↑y) := by
    simp [pos,Nat.mul_comm y,Nat.mul_add_div hw,Nat.div_eq_of_lt hx,
      Nat.mod_eq_of_lt hx]
  have hi : y*w+x < w*h := by
    have hz := Nat.mul_le_mul_right w hy
    rw [Nat.succ_mul] at hz
    rw [Nat.mul_comm w]
    omega
  rw [image_at,← hp]
  simp only [marks,List.mem_map_of_injective (pos_injective w),
    List.mem_filter,List.mem_range,and_iff_right hi]

theorem pa_marks : marks 6 9 pa =
    [(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(2,1),(3,1),(0,2),(1,2),(2,2),(3,2),(4,2),(5,2),(2,3),(3,3),(0,4),(2,4),(4,4),(1,5),(5,5),(0,6),(4,6),(1,7),(5,7),(0,8),(4,8)] := by
  decide +kernel

theorem pb_marks : marks 6 9 pb =
    [(0,0),(1,0),(4,0),(5,0),(0,2),(1,2),(4,2),(5,2),(0,4),(2,4),(3,4),(4,4),(1,5),(2,5),(3,5),(5,5),(0,6),(2,6),(3,6),(4,6),(1,7),(2,7),(3,7),(5,7),(0,8),(2,8),(4,8)] := by
  decide +kernel

theorem sa_marks : marks 5 11 sa =
    [(0,0),(2,0),(0,1),(1,1),(3,1),(1,2),(2,2),(2,3),(3,3),(4,3),(2,4),(0,5),(2,5),(4,5),(0,6),(1,6),(3,6),(1,7),(2,7),(2,8),(3,8),(4,8),(2,9),(4,10)] := by
  decide +kernel

theorem sb_marks : marks 5 11 sb =
    [(0,0),(2,0),(0,1),(1,2),(2,2),(3,2),(1,3),(2,3),(4,3),(2,4),(3,4),(0,5),(2,5),(4,5),(0,6),(1,7),(2,7),(3,7),(1,8),(2,8),(4,8),(2,9),(3,9),(4,10)] := by
  decide +kernel

def Y₁ : Y := single 1 1
def J₄ : Y := 1 + Y₁ + Y₁^2 + Y₁^3
def J₅ : Y := J₄ + Y₁^4
def alt : Y := 1 - Y₁ + Y₁^2 - Y₁^3 + Y₁^4
def U : XY := single 0 J₅ + single 1 J₄
def H : XY := single 0 alt + single 4 alt
def V : XY := H + single 2 1
def Vr : XY := H + single 2 (Y₁^4)
def A : XY := U * V
def B : XY := U * Vr

set_option maxHeartbeats 3000000 in
theorem plane_a : image 6 9 pa = A := by
  rw [image,pa_marks]
  norm_num [A,U,V,H,J₅,J₄,alt,Y₁,dot,mul_add,add_mul,sub_mul,mul_sub,
    single_add,single_sub,single_mul_single,single_pow]
  simp only [show (1:Y) = single 0 1 from rfl]
  abel

set_option maxHeartbeats 3000000 in
theorem plane_b : image 6 9 pb = B := by
  rw [image,pb_marks]
  norm_num [B,U,Vr,H,J₅,J₄,alt,Y₁,dot,mul_add,add_mul,sub_mul,mul_sub,
    single_add,single_sub,single_mul_single,single_pow]
  simp only [show (1:Y) = single 0 1 from rfl]
  abel

end Diffraction.Direct

