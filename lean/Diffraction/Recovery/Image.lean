import Diffraction.General.FourierBasic
import Diffraction.Decoder

/-!
# Row-major image serialization for the parity decoder

A bit list is stored with the largest index first, so the last spatial
site is exactly the first bit returned by Euclidean reduction modulo two.
The reference is at `(-1,0)`, one position before the first site.
-/

set_option autoImplicit false
noncomputable section
namespace Diffraction.Recovery
open Diffraction.General AddMonoidAlgebra

def pixel (w n : ℕ) : XY := dot (n % w : ℕ) (n / w : ℕ) 1

/-- Build the image from the descending list of bits. -/
def raster (w : ℕ) : List Bool → XY
  | [] => 0
  | b :: bs => raster w bs + if b then pixel w bs.length else 0

/-- Read the first `n` row-major sites of a binary image. -/
def pixelBits (w : ℕ) (p : XY) : ℕ → List Bool
  | 0 => []
  | n + 1 => decide (atXY p (n % w : ℕ) (n / w : ℕ) = 1) :: pixelBits w p n

@[simp] theorem pixelBits_length (w : ℕ) (p : XY) (n : ℕ) :
    (pixelBits w p n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pixelBits, ih]

variable {w h : ℕ} {p : XY}

private theorem index_iff (hw : 0 < w) (n : ℕ) (x y : ℤ) :
    ((↑(n%w : ℕ) : ℤ) = x ∧ (↑(n/w : ℕ) : ℤ) = y) ↔
      0 ≤ x ∧ x < w ∧ 0 ≤ y ∧ x.toNat + w * y.toNat = n := by
  constructor
  · rintro ⟨rfl,rfl⟩
    exact ⟨by omega,by exact_mod_cast Nat.mod_lt n hw,Int.natCast_nonneg _,by simpa only [Int.toNat_natCast] using Nat.mod_add_div n w⟩
  · rintro ⟨hx,hx',hy,rfl⟩
    have hlt : x.toNat < w := by omega
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt, Nat.add_mul_div_left _ _ hw,
      Nat.div_eq_of_lt hlt, zero_add, Int.toNat_of_nonneg hx, Int.toNat_of_nonneg hy]
    exact ⟨rfl,rfl⟩

private theorem raster_partial (hw : 0 < w) (hp : General.Binary p) (n : ℕ) (x y : ℤ) :
    atXY (raster w (pixelBits w p n)) x y =
      if 0 ≤ x ∧ x < w ∧ 0 ≤ y ∧ x.toNat + w * y.toNat < n then atXY p x y else 0 := by
  induction n with
  | zero => simp [pixelBits,raster,atXY]
  | succ n ih =>
    have hadd (a b : XY) : atXY (a+b) x y = atXY a x y + atXY b x y := by
      simp only [atXY, coeff_add, Finsupp.add_apply]
    rw [pixelBits,raster,pixelBits_length,hadd,ih]
    by_cases he : (↑(n%w : ℕ) : ℤ) = x ∧ (↑(n/w : ℕ) : ℤ) = y
    · obtain ⟨hx,hx',hy,hn⟩ := (index_iff hw n x y).mp he
      rcases hp x y with ht | ht <;>
        simp [ht,hx,hx',hy,hn,pixel,dot_at,he,show atXY 0 x y = 0 from rfl]
    · have hz : atXY (pixel w n) x y = 0 := by rw [pixel,dot_at,if_neg he]
      have hb : (0 ≤ x ∧ x < w ∧ 0 ≤ y ∧ x.toNat + w*y.toNat < n+1) ↔
          (0 ≤ x ∧ x < w ∧ 0 ≤ y ∧ x.toNat + w*y.toNat < n) := by
        rw [index_iff hw n x y] at he
        omega
      simp only [hb]
      split_ifs <;> simp only [hz, show atXY 0 x y = 0 from rfl, add_zero]

/-- Every binary mask in the stated rectangle survives serialization,
including every zero site and the two possible boundary electrodes. -/
theorem raster_bits (hw : 0 < w) (hp : General.Binary p) (hb : InBox w h p) :
    raster w (pixelBits w p (w*h)) = p := by
  apply plane_ext
  intro x y
  rw [raster_partial hw hp]
  by_cases hz : atXY p x y = 0
  · simp [hz]
  obtain ⟨hx,hx',hy,hy'⟩ := hb x y hz
  have hbound := Nat.mul_le_mul_left w (show y.toNat+1 ≤ h by omega)
  rw [Nat.mul_add, Nat.mul_one] at hbound
  rw [if_pos ⟨hx,hx',hy,by omega⟩]

end Diffraction.Recovery
