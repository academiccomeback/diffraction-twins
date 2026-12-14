import Diffraction.Returns.Encode
import Diffraction.General.FourierGrid

set_option autoImplicit false
noncomputable section
namespace Diffraction.Returns
open General AddMonoidAlgebra Finset
open scoped Pointwise


/-! # Equal diffraction implies equal keys

The map to rational numbers evaluates x at 64 and y at 64^11.
We apply it only after passing from equality on the torus to a Laurent
identity. A modular reduction is the final, one-way implication. -/

def sheet (S : Pattern) : XY := ∑ i ∈ S, dot (i%6:ℕ) (i/6:ℕ) 1

def forward (S : Pattern) : ℕ := ∑ i ∈ S, 2^low i
def backward (S : Pattern) : ℕ := ∑ i ∈ S, 2^(6*(93-lagIndex i))

variable {S T : Pattern}

theorem forward_small (h : Legal S) : forward S < 2^564 := by
  rw [forward,← sum_image low_inj.injOn]
  apply sum_bits_lt
  intro t ht
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
  have := lag_bound (h i hi)
  unfold low
  omega

theorem ink_parts (h : Legal S) : ink S = forward S + 2^564 * backward S := by
  rw [ink_sum h, forward, backward, Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have := lag_bound (h i hi)
  rw [← pow_add]
  unfold high
  congr 1
  omega

def key (S : Pattern) : ℕ := (forward S * backward S) % 18446744073709551557

theorem fingerprint_ink (h : Legal S) : fingerprint (ink S) = key S := by
  have b := forward_small h
  simp only [fingerprint,ink_parts h,Nat.shiftLeft_eq,one_mul,Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (by positivity : 0 < 2^564),
    Nat.mod_eq_of_lt b,Nat.div_eq_of_lt b,zero_add,key]

def evalHom (k : ℤ) : Multiplicative ℤ →* ℚ where
  toFun i := (2:ℚ)^(k*i.toAdd)
  map_one' := by simp
  map_mul' i j := by simp only [toAdd_mul,mul_add,zpow_add₀ (by norm_num : (2:ℚ) ≠ 0)]

def evalRow : Y →+* ℚ :=
  liftNCRingHom (Int.castRingHom ℚ) (evalHom 66) (fun _ _ => Commute.all _ _)

def evalPlane : XY →+* ℚ :=
  liftNCRingHom evalRow (evalHom 6) (fun _ _ => Commute.all _ _)

theorem eval_dot (x y : ℤ) :
    evalPlane (dot x y 1) = (2:ℚ)^(6*x+66*y) := by
  simp only [evalPlane,dot,liftNCRingHom_single,evalRow,evalHom,MonoidHom.coe_mk,
    OneHom.coe_mk,toAdd_ofAdd,map_one,one_mul,zpow_add₀ (by norm_num : (2:ℚ) ≠ 0)]
  rw [mul_comm]

theorem eval_forward (S : Pattern) : evalPlane (sheet S) = (forward S:ℚ) := by
  simp only [sheet,forward,map_sum,eval_dot,Nat.cast_sum,Nat.cast_pow,Nat.cast_ofNat]
  refine sum_congr rfl fun i _ => ?_
  rw [← zpow_natCast]
  congr 1
  unfold low lagIndex
  omega

theorem eval_backward (h : Legal S) :
    (2:ℚ)^558 * evalPlane (turn (sheet S)) = (backward S:ℚ) := by
  simp only [sheet,backward,map_sum,dot_turn,eval_dot,Finset.mul_sum,Nat.cast_sum,Nat.cast_pow,
    Nat.cast_ofNat]
  refine sum_congr rfl fun i hi => ?_
  have := lag_bound (h i hi)
  rw [← zpow_natCast,← zpow_natCast,← zpow_add₀ (by norm_num : (2:ℚ) ≠ 0)]
  congr 1
  unfold lagIndex at *
  omega

theorem eval_corr (h : Legal S) :
    (2:ℚ)^558 * evalPlane (corr (sheet S)) = ((forward S * backward S:ℕ):ℚ) := by
  rw [corr,map_mul,Nat.cast_mul,← eval_backward h,eval_forward,mul_left_comm]

theorem key_of_corr (hs : Legal S) (ht : Legal T) (e : corr (sheet S) = corr (sheet T)) :
    key S = key T := by
  have eq := eval_corr hs
  rw [e,eval_corr ht] at eq
  have h : forward T * backward T = forward S * backward S := by exact_mod_cast eq
  rw [key,key,h]

theorem key_of_intensity (hs : Legal S) (ht : Legal T)
    (e : ∀ u v, intensity (sheet S) u v = intensity (sheet T) u v) : key S = key T :=
  key_of_corr hs ht (intensity_eq_iff.mp e)

end Diffraction.Returns
