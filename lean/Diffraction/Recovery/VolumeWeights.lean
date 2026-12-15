import Diffraction.Recovery.VolumeRows
import Diffraction.Recovery.MeshMasks

/-!
# Interpretation of the integer face weights

The checks use exactly the prescribed material, with one subdivision
parameter per square. The harmonic face conductances, electrode factors
and insulated faces agree with the real-valued network.
-/

set_option autoImplicit false
noncomputable section
namespace Diffraction.Volume.Check
open Finset
open Diffraction.Continuum.Check (medium refined square_cast)

def conductivity (d : ℕ) (b : Bool) : ℝ := if b then 1 else 1/(d:ℝ)

theorem conductivity_lower {d : ℕ} (hd : 0 < d) (b : Bool) :
    1/(d:ℝ) ≤ conductivity d b := by
  have h : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  cases b <;> simp only [conductivity,Bool.false_eq_true,if_false,if_true]
  · exact le_rfl
  exact (div_le_one (by positivity : (0:ℝ)<d)).mpr h

namespace Design
variable {t : Design}

def grid (t : Design) :=
  network t.cols t.rows (refined t.mesh (medium t.width t.mask t.den))

theorem coeff_cast (hd : 0 < t.den) (b : Bool) :
    (t.coeff b : ℝ) / t.factor = conductivity t.den b := by
  cases b <;> simp only [coeff,factor,conductivity,Bool.false_eq_true,if_false,if_true,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one] <;> field_simp

theorem link_cast (hd : 0 < t.den) (a b : Bool) :
    (t.link a b : ℝ) / t.factor = face (conductivity t.den a) (conductivity t.den b) := by
  cases a <;> cases b <;> simp [link,coeff,factor,conductivity,face] <;> field_simp <;> ring

theorem horiz_cast (hd : 0 < t.den) (k j : ℕ) :
    (t.horiz k j : ℝ) / t.factor = t.grid.x j k := by
  simp only [horiz,beq_iff_eq,grid,network]
  split_ifs
  · rw [Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc,coeff_cast hd]
    rfl
  · rw [Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc,coeff_cast hd]
    rfl
  exact link_cast hd _ _

theorem vert_cast (hd : 0 < t.den) (i k : ℕ) :
    (t.vert i k : ℝ) / t.factor = t.grid.y i k := by
  simp only [vert,Bool.or_eq_true,beq_iff_eq,grid,network]
  split_ifs
  · simp
  exact link_cast hd _ _

theorem valid (hw : 0 < t.cols) (hd : 0 < t.den) : t.grid.Valid (1/t.den) := by
  apply network_valid hw (by positivity)
  intro i j
  exact conductivity_lower hd (t.occupied i j)

@[simp] theorem vert_start (t : Design) (i : ℕ) : t.vert i 0 = 0 := by simp [vert]
@[simp] theorem vert_end (t : Design) (i : ℕ) : t.vert i t.rows = 0 := by simp [vert]

end Design

def unpack (t : Design) (f : ℕ → ℕ) : Sheet :=
  fun i j => (digit (f (j+1)) t.cols i : ℝ) / scale

theorem scale_pos : (0:ℝ) < scale := by norm_num [scale]

variable {t : Design} {i j : ℕ}

theorem x_in (f : ℕ → ℕ) (hi : i < t.cols) (j : ℕ) :
    grad t.cols 1 (row (unpack t f) j) i =
      ((digit (f (j+1)) t.cols i : ℝ) - left (f (j+1)) t.cols i) / scale := by
  rw [grad,internal hi,sub_div]
  cases i with
  | zero => simp [left,row,unpack]
  | succ i =>
    rw [internal (by omega : i < t.cols)]
    simp [left,row,unpack]

theorem x_out (f : ℕ → ℕ) (hi : i < t.cols) (j : ℕ) :
    grad t.cols 1 (row (unpack t f) j) (i+1) =
      ((right (f (j+1)) t.cols i scale : ℝ) - digit (f (j+1)) t.cols i) / scale := by
  rw [grad,internal hi,sub_div,right]
  split_ifs with he
  · rw [he,last,div_self scale_pos.ne']
    rfl
  rw [internal (by omega : i+1 < t.cols)]
  rfl

/-- Exterior vertical voltages need no constraint because their weights vanish. -/
theorem y_in (f : ℕ → ℕ) (hj : j < t.rows) (i p : ℕ) :
    (t.vert i j : ℝ) * grad t.rows 0 (unpack t f i) j ^ p =
      t.vert i j * (((digit (f (j+1)) t.cols i : ℝ) - digit (f j) t.cols i) / scale)^p := by
  cases j with
  | zero => simp
  | succ j =>
    rw [grad,internal hj,internal (by omega : j < t.rows),sub_div]
    rfl

theorem y_out (f : ℕ → ℕ) (hj : j < t.rows) (i : ℕ) :
    (t.vert i (j+1) : ℝ) * grad t.rows 0 (unpack t f i) (j+1) =
      t.vert i (j+1) * (((digit (f (j+2)) t.cols i : ℝ) - digit (f (j+1)) t.cols i) / scale) := by
  by_cases he : j+1 = t.rows
  · rw [he,Design.vert_end]
    simp
  rw [grad,internal hj,internal (by omega : j+1 < t.rows),sub_div]
  rfl

end Diffraction.Volume.Check

