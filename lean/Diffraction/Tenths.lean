import Diffraction.ArrayOrders

/-! Two auxiliary readings between the integer orders of the finite array.
The tenth-step directions use a real quadratic field. The coefficient
pair (p,q) below denotes the real number p + q sqrt(5). -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Twelfth.Tenths
open Enumeration.Manifest Enumeration.Grid Recovery Finset AddMonoidAlgebra
open scoped Real ComplexConjugate

abbrev Coef := ℤ × ℤ

def val (c : Coef) : ℝ := c.1 + c.2 * √5

def cosine (i : ℤ) : Coef :=
  match (i%10).toNat with
  | 0 => (4,0)
  | 1 => (1,1)
  | 2 => (-1,1)
  | 3 => (1,-1)
  | 4 => (-1,-1)
  | 5 => (-4,0)
  | 6 => (-1,-1)
  | 7 => (1,-1)
  | 8 => (-1,1)
  | _ => (1,1)

theorem cosine_exact (i : ℤ) : 4 * Real.cos ((i:ℝ)*π/5) = val (cosine i) := by
  have f := Real.cos_pi_div_five
  have g : Real.cos (2*(π/5)) = (-1+√5)/4 := by
    rw [Real.cos_two_mul,f]
    have h := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
    linear_combination 1/8 * h
  have e : (i:ℝ)*π/5 = (↑(i%10) : ℝ)*π/5 + ↑(i/10 : ℤ) * (2*π) := by
    have h := congrArg (fun x : ℤ => (x:ℝ)) (Int.emod_add_mul_ediv i 10)
    simp only [Int.cast_add,Int.cast_mul,Int.cast_ofNat] at h
    linear_combination -(π/5)*h
  rw [e,Real.cos_add_int_mul_two_pi]
  have aux (k : ℤ) (hk : 0 ≤ k) (hl : k < 10) :
      4 * Real.cos ((k:ℝ)*π/5) = val (cosine k) := by
    have a3 : Real.cos (3*π/5) = - ((-1+√5)/4) := by
      rw [show 3*π/5 = π-2*(π/5) by ring,Real.cos_pi_sub,g]
    have a4 : Real.cos (4*π/5) = - ((1+√5)/4) := by
      rw [show 4*π/5 = π-π/5 by ring,Real.cos_pi_sub,f]
    have a6 : Real.cos (6*π/5) = - ((1+√5)/4) := by
      rw [show 6*π/5 = π/5+π by ring,Real.cos_add_pi,f]
    have a7 : Real.cos (7*π/5) = - ((-1+√5)/4) := by
      rw [show 7*π/5 = 2*(π/5)+π by ring,Real.cos_add_pi,g]
    have a8 : Real.cos (8*π/5) = (-1+√5)/4 := by
      rw [show 8*π/5 = -(2*(π/5)) + 2*π by ring,Real.cos_add_two_pi,Real.cos_neg,g]
    have a9 : Real.cos (9*π/5) = (1+√5)/4 := by
      rw [show 9*π/5 = -(π/5) + 2*π by ring,Real.cos_add_two_pi,Real.cos_neg,f]
    have a2 : Real.cos (2*π/5) = (-1+√5)/4 := by rwa [mul_div_assoc]
    have a5 : Real.cos (5*π/5) = -1 := by rw [show 5*π/5 = π by ring,Real.cos_pi]
    have c0 : cosine 0 = (4,0) := rfl
    have c1 : cosine 1 = (1,1) := rfl
    have c2 : cosine 2 = (-1,1) := rfl
    have c3 : cosine 3 = (1,-1) := rfl
    have c4 : cosine 4 = (-1,-1) := rfl
    have c5 : cosine 5 = (-4,0) := rfl
    have c6 : cosine 6 = (-1,-1) := rfl
    have c7 : cosine 7 = (1,-1) := rfl
    have c8 : cosine 8 = (-1,1) := rfl
    have c9 : cosine 9 = (1,1) := rfl
    interval_cases k <;> norm_num [val,f,a2,a3,a4,a5,a6,a7,a8,a9,
      c0,c1,c2,c3,c4,c5,c6,c7,c8,c9] <;> ring
  have h := aux (i%10) (Int.emod_nonneg _ (by decide)) (Int.emod_lt_of_pos _ (by decide))
  simpa only [cosine,Int.emod_emod] using h

def axis (d : Bool) : Axis := if d then 1 else 0

def ray (d : Bool) : Frequency Axis := fun i => if i = axis d then 1/10 else 0

theorem projection (d : Bool) (z : Site Axis) :
    4 * (phasor (ray d) z).re = val (cosine (z (axis d))) := by
  rw [← cosine_exact,phasor]
  have e : 2 * (π:ℂ) * Complex.I * (∑ i, (ray d i : ℂ) * z i) =
      (↑((z (axis d):ℝ)*π/5):ℂ)*Complex.I := by
    simp [ray,apply_ite Complex.ofReal,ite_mul]
    ring
  rw [e,Complex.exp_ofReal_mul_I_re]

theorem term (d : Bool) (x y : Site Axis) :
    4 * (phasor (ray d) x * conj (phasor (ray d) y)).re =
      val (cosine (x (axis d) - y (axis d))) := by
  rw [← phasor_neg,← phasor_add,projection]
  simp [sub_eq_add_neg]

theorem val_sum {α : Type*} (f : α → Coef) (s : Finset α) :
    val (∑ i ∈ s, f i) = ∑ i ∈ s, val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [val]
  | insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,← ih]
    simp [val]
    ring

theorem val_sub (a b : Coef) : val (a-b) = val a - val b := by
  simp [val]
  ring

end Diffraction.Twelfth.Tenths
