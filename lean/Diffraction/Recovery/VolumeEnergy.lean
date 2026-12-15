import Diffraction.Recovery.VolumeWeights

/-!
# Local face energies and residuals are exact

The energy is charged once to each face, whereas residuals use the
signed flux of all four incident faces. A single common scaling
converts the integer checks into real energy and squared residual norm.
-/

set_option autoImplicit false
noncomputable section
namespace Diffraction.Volume
open Finset

namespace Grid

def localEnergy (t : Grid) (u : Sheet) (i j : ℕ) : ℝ :=
  t.x j i * grad t.w 1 (row u j) i ^ 2 +
  t.y i j * grad t.h 0 (u i) j ^ 2 +
  if i+1 = t.w then t.x j (i+1) * grad t.w 1 (row u j) (i+1) ^ 2 else 0

theorem terminal_sum {w : ℕ} (hw : 0 < w) (f : Line) :
    ∑ i ∈ range w, (if i+1 = w then f (i+1) else 0) = f w := by
  rw [sum_eq_single_of_mem (w-1) (mem_range.mpr (by omega)),Nat.sub_add_cancel hw,if_pos rfl]
  intro i _ h
  exact if_neg (by omega)

theorem sum_local {t : Grid} {c : ℝ} (ht : t.Valid c) (u : Sheet) :
    (∑ j ∈ range t.h, ∑ i ∈ range t.w, t.localEnergy u i j) = t.energy u := by
  have hx (j : ℕ) : ∑ i ∈ range t.w, (if i+1 = t.w then
      t.x j (i+1) * grad t.w 1 (row u j) (i+1) ^ 2 else 0) =
      t.x j t.w * grad t.w 1 (row u j) t.w ^ 2 :=
    terminal_sum ht.width (fun k => t.x j k * grad t.w 1 (row u j) k ^ 2)
  have hy (i : ℕ) (hi : i ∈ range t.w) : lineEnergy t.h 0 (t.y i) (u i) =
      ∑ j ∈ range t.h, t.y i j * grad t.h 0 (u i) j ^ 2 := by
    rw [lineEnergy,sum_range_succ,ht.stop i (mem_range.mp hi),zero_mul,add_zero]
  simp only [localEnergy,sum_add_distrib,hx,energy]
  rw [sum_congr rfl hy, sum_comm (s := range t.w) (t := range t.h)]
  simp only [lineEnergy,sum_range_succ,sum_add_distrib]
  ring

end Grid

namespace Check
open Diffraction.Continuum.Check (square_cast)
variable {t : Design} {i j : ℕ}

def localCost (t : Design) (b : Bool) (f : ℕ → ℕ) (i j : ℕ) : ℕ :=
  t.node b i j (left (f (j+1)) t.cols i) (digit (f (j+1)) t.cols i)
    (right (f (j+1)) t.cols i scale) (digit (f j) t.cols i) (digit (f (j+2)) t.cols i)

theorem typed_row (t : Design) (b : Bool) (f : ℕ → ℕ) (j : ℕ) :
    t.total b j (f j) (f (j+1)) (f (j+2)) =
      ∑ i ∈ range t.cols, localCost t b f i j :=
  row_sum t b j t.cols _ _ _ _

theorem energy_node (hd : 0 < t.den) (f : ℕ → ℕ) (hi : i < t.cols) (hj : j < t.rows) :
    (localCost t false f i j : ℝ) / (t.factor * (scale:ℝ)^2) =
      t.grid.localEnergy (unpack t f) i j := by
  simp only [localCost,Design.node,Bool.false_eq_true,if_false,beq_iff_eq,
    Nat.cast_add,Nat.cast_mul,square_cast,Grid.localEnergy,← Design.horiz_cast hd,
    ← Design.vert_cast hd,show t.grid.w = t.cols from rfl,show t.grid.h = t.rows from rfl,
    x_in f hi,x_out f hi]
  rw [div_mul_eq_mul_div (t.vert i j : ℝ),y_in f hj]
  split_ifs <;> simp only [Nat.cast_mul,Nat.cast_zero,square_cast] <;> ring

theorem residual_node (hd : 0 < t.den) (f : ℕ → ℕ) (hi : i < t.cols) (hj : j < t.rows) :
    (localCost t true f i j : ℝ) / ((t.factor:ℝ)*scale)^2 =
      (t.grid.residual 1 (unpack t f) i j)^2 := by
  have hy := y_in f hj i 1
  rw [pow_one,pow_one] at hy
  simp only [localCost,Design.node,if_true,square_cast,Nat.cast_add,Nat.cast_mul,
    Grid.residual,balance,flow,← Design.horiz_cast hd,← Design.vert_cast hd,
    show t.grid.w = t.cols from rfl,show t.grid.h = t.rows from rfl,x_in f hi,x_out f hi]
  rw [div_mul_eq_mul_div (t.vert i j : ℝ),hy,
    div_mul_eq_mul_div (t.vert i (j+1) : ℝ),y_out f hj]
  ring

def upper (t : Design) (e : ℕ) : ℝ := e / (t.factor * (scale:ℝ)^2)
def errorSq (t : Design) (s : ℕ) : ℝ := s / ((t.factor:ℝ)*scale)^2
def lower (t : Design) (e s : ℕ) : ℝ :=
  upper t e - ((t.cols:ℝ)^2 / (1/t.den)) * errorSq t s

theorem Certified.interpret {e s : ℕ} (hw : 0 < t.cols) (hd : 0 < t.den)
    (he : Certified t e s) :
    ∃ u, t.grid.energy u = upper t e ∧ t.grid.normSq (t.grid.residual 1 u) = errorSq t s := by
  obtain ⟨_,_,_,_,hs⟩ := he
  obtain ⟨_,f,_,_,_,_,eq⟩ := hs.interpret
  rw [Nat.Ico_zero_eq_range] at eq
  refine ⟨unpack t f,?_,?_⟩
  · have he := eq false
    simp only [Bool.false_eq_true,if_false,typed_row] at he
    rw [← Grid.sum_local (t.valid hw hd),upper,he]
    simp only [Nat.cast_sum,sum_div]
    exact sum_congr rfl fun j hj => sum_congr rfl fun i hi =>
      (energy_node hd f (mem_range.mp hi) (mem_range.mp hj)).symm
  have hs := eq true
  simp only [if_true,typed_row] at hs
  rw [Grid.normSq,errorSq,hs]
  simp only [Nat.cast_sum,sum_div]
  exact sum_congr rfl fun j hj => sum_congr rfl fun i hi =>
    (residual_node hd f (mem_range.mp hi) (mem_range.mp hj)).symm

theorem Certified.enclose {e s : ℕ} (hw : 0 < t.cols) (hd : 0 < t.den)
    (he : Certified t e s) :
    lower t e s ≤ t.grid.conductance ∧ t.grid.conductance ≤ upper t e := by
  obtain ⟨u,hE,hS⟩ := he.interpret hw hd
  have ht := t.valid hw hd
  rw [lower,← hE,← hS]
  exact ⟨ht.conductance_lower u,ht.conductance_le u⟩

end Check
end Diffraction.Volume

