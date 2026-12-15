import Diffraction.Recovery.Angle
import Diffraction.Recovery.Parity
import Diffraction.Enumeration.Grid
import Mathlib.Tactic.LinearCombination

/-!
# Exact fourth- and sixth-root detectors

An integer pair `(a,b)` encodes `a+bz`. At a sixth turn, z²=z−1.
At a quarter turn, z²=−1. These recurrences determine the exact
complex phase at every lattice point, including negative indices.
-/

set_option autoImplicit false
namespace Diffraction.Recovery.Levels
open Enumeration.Manifest
open scoped ComplexConjugate Real

inductive Mode where
  | sixth
  | quarter
  | diagonal
  deriving DecidableEq

abbrev Pair := ℤ × ℤ

namespace Mode
def trace : Mode → ℤ
  | .sixth => 1
  | _ => 0

noncomputable def angle : Mode → ℝ
  | .sixth => π/3
  | _ => π/2

noncomputable def z (d : Mode) := root d.angle

noncomputable def frequency : Mode → Frequency Axis
  | .sixth => ![0,1/6,0]
  | .quarter => ![0,1/4,0]
  | .diagonal => ![1/4,-1/4,0]

def index : Mode → Site Axis → ℤ
  | .sixth, p => p 1
  | .quarter, p => p 1
  | .diagonal, p => p 0 - p 1

noncomputable def value (d : Mode) (p : Pair) : ℂ := p.1 + p.2*d.z

def rotate (d : Mode) (p : Pair) : Pair := (-p.2,p.1 + d.trace*p.2)

def turn (d : Mode) : ℕ → Pair
  | 0 => (1,0)
  | n+1 => d.rotate (turn d n)

def unit (d : Mode) : ℤ → Pair
  | .ofNat n => d.turn n
  | .negSucc n =>
    let p := d.turn (n+1)
    (p.1+d.trace*p.2,-p.2)

def squared (d : Mode) (p : Pair) : ℤ := p.1^2 + d.trace*p.1*p.2 + p.2^2

theorem norm_z (d : Mode) : d.z * conj d.z = 1 := root_norm d.angle

theorem trace_z (d : Mode) : d.z + conj d.z = d.trace := by
  rw [Complex.add_conj,z,root,Complex.exp_ofReal_mul_I_re]
  cases d <;> norm_num [angle,trace,Real.cos_pi_div_three]

theorem quarter_z : quarter.z = Complex.I := by
  rw [z,show quarter.angle = π/2 from rfl,root,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.exp_pi_div_two_mul_I]

theorem diagonal_z : diagonal.z = Complex.I := quarter_z

theorem value_add (d : Mode) (p q : Pair) : d.value (p+q) = d.value p + d.value q := by
  simp [value]
  ring

theorem value_neg (d : Mode) (p : Pair) : d.value (-p) = -d.value p := by
  simp [value,add_comm]

@[simp] theorem value_zero (d : Mode) : d.value 0 = 0 := by simp [value]

theorem value_rotate (d : Mode) (p : Pair) :
    d.value (d.rotate p) = d.value p * d.z := by
  simp only [value,rotate,Int.cast_neg,Int.cast_add,Int.cast_mul]
  linear_combination (p.2:ℂ) * d.norm_z - (p.2:ℂ) * d.z * d.trace_z

theorem value_turn (d : Mode) (n : ℕ) : d.value (d.turn n) = d.z^n := by
  induction n with
  | zero => simp [turn,value]
  | succ n ih => rw [turn,value_rotate,ih,pow_succ]

theorem value_unit (d : Mode) (n : ℤ) : d.value (d.unit n) = d.z^n := by
  cases n with
  | ofNat n => rw [unit,value_turn,Int.ofNat_eq_natCast,zpow_natCast]
  | negSucc n =>
    have hi : d.z ≠ 0 := Complex.exp_ne_zero _
    have hz : conj d.z = d.z⁻¹ := eq_inv_of_mul_eq_one_right d.norm_z
    rw [zpow_negSucc,← inv_pow,← hz,← map_pow,← value_turn]
    simp only [value,unit,Int.cast_neg,Int.cast_add,Int.cast_mul,map_add,map_intCast,map_mul]
    rw [← d.trace_z]
    ring

theorem phase (d : Mode) (p : Site Axis) :
    phasor d.frequency p = d.value (d.unit (d.index p)) := by
  rw [phasor,value_unit,z,root,← Complex.exp_int_mul]
  apply congrArg Complex.exp
  rw [Fin.sum_univ_three,show d.frequency 2 = 0 by cases d <;> rfl]
  cases d <;>
    simp only [frequency,index,angle,Matrix.cons_val_zero,Matrix.cons_val_one] <;> push_cast <;> ring

theorem value_sq (d : Mode) (p : Pair) : (d.squared p : ℂ) = d.value p * conj (d.value p) := by
  simp only [squared,value,Int.cast_add,Int.cast_pow,Int.cast_mul,map_add,map_mul,map_intCast]
  linear_combination -(p.2:ℂ)^2 * d.norm_z - (p.1:ℂ)*(p.2:ℂ)*d.trace_z

theorem power_of_value {a : Mask Axis} {d : Mode} {p : Pair}
    (h : evaluate d.frequency a = d.value p) : power a d.frequency = d.squared p := by
  apply Complex.ofReal_injective
  rw [← evaluate_correlation,correlation,map_mul,evaluate_invert,h,
    Complex.ofReal_intCast,value_sq]

end Mode
end Diffraction.Recovery.Levels

