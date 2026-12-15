import Diffraction.Optics.TwinDigits

set_option autoImplicit false
noncomputable section
namespace Diffraction.Optics
open Atlas
open Finset Routing

open Enumeration Enumeration.Manifest Enumeration.Grid


/-! A digit certificate. No no-carry assumption is made for the
base-four product. Subtracting the already assigned product accounts
for all carries from the lower digits. -/

variable {n i a u v : ℕ}

theorem four_bit (i : ℕ) : 2^(2*i) = (4:ℕ)^i := by rw [pow_mul];rfl

theorem assign (u i n l r : ℕ) :
    addEnds u (2*i) (2*(i+n+1)) l r =
    u + l*4^i + r*4^(i+n+1) := by
  rw [addEnds,Nat.shiftLeft_eq,Nat.shiftLeft_eq,four_bit,four_bit]

theorem put_inside (u i n l r y : ℕ) :
    u + 4^i*(l+4*y+r*4^(n+1)) =
      addEnds u (2*i) (2*(i+n+1)) l r + 4^(i+1)*y := by
  rw [assign,show i+n+1=i+(n+1) by omega,pow_add 4 i (n+1),pow_succ 4 i]
  ring

theorem put_binary (u i n a : ℕ) :
    u + 2^i*a =
    addEnds u i (i+n+1) (a &&& 1) (a >>> (n+1)) + 2^(i+1)*middle n a := by
  conv => lhs; rw [word_pair n a]
  rw [addEnds,Nat.shiftLeft_eq,Nat.shiftLeft_eq,show i+n+1=i+(n+1) by omega,
    pow_add 2 i (n+1),pow_succ 2 i]
  ring

theorem four_multiple (h : 0 < i) : 4^i % 4 = 0 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  rw [pow_succ,Nat.mul_mod_left]

theorem assigned_one (h : 0 < i) (hu : u % 4 = 1) (n l r : ℕ) :
    addEnds u (2*i) (2*(i+n+1)) l r % 4 = 1 := by
  rw [assign,Nat.add_mod,Nat.mul_mod r,four_multiple (by omega : 0 < i+n+1),mul_zero,
    Nat.zero_mod,Nat.add_zero,Nat.add_mod,Nat.mul_mod l,four_multiple h,mul_zero,
    Nat.zero_mod,Nat.add_zero,hu]

theorem subtract (u v i a b : ℕ) :
    (((u + 4^i*a)*(v + 4^i*b) - u*v) >>> (2*i)) &&& 3 =
      (u*b+v*a+4^i*a*b) % 4 := by
  have e : (u + 4^i*a)*(v + 4^i*b) = u*v + (u*b+v*a+4^i*a*b)*4^i := by ring
  rw [e,Nat.add_sub_cancel_left,Nat.shiftRight_eq_div_pow,four_bit,
    Nat.mul_div_cancel _ (by positivity),
    show 3 = 2^2 - (1:ℕ) by decide,Nat.and_two_pow_sub_one_eq_mod]

theorem residual (h : 0 < i) (hu : u % 4 = 1) (hv : v % 4 = 1)
    (a b : ℕ) (ha : a % 4 ≤ 1) (hb : b % 4 ≤ 1) :
    (((u + 4^i*a)*(v + 4^i*b) - u*v) >>> (2*i)) &&& 3 = a%4 + b%4 := by
  rw [subtract,Nat.add_mod,Nat.mul_mod (4^i*a),Nat.mul_mod (4^i) a,four_multiple h]
  simp only [zero_mul,Nat.zero_mod,add_zero,Nat.mod_mod]
  rw [Nat.add_mod,Nat.mul_mod u,Nat.mul_mod v,hu,hv,one_mul,one_mul,Nat.mod_mod,
    Nat.mod_mod,Nat.mod_eq_of_lt (by omega)]
  omega

theorem front_digit (_h : a < 2^(n+2)) :
    spread (n+2) a % 4 = a &&& 1 := by
  rw [← value_four,value_low,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt]
  have := bval_le a 0
  rw [hd_eq] at this
  omega

theorem back_digit (h : a < 2^(n+2)) :
    spread (n+2) (rev (n+2) a) % 4 = a >>> (n+1) := by
  rw [← value_four,mirror_high h,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (lt_of_le_of_lt (last_le h) (by decide))]

theorem next_digit (h : 0 < i) (hu : u%4 = 1) (hv : v%4 = 1) (ha : a < 2^(n+2)) :
    ((((u+4^i*spread (n+2) a)*(v+4^i*spread (n+2) (rev (n+2) a)) - u*v)
      >>> (2*i)) &&& 3) = (a &&& 1) + (a >>> (n+1)) := by
  rw [residual h hu hv,front_digit ha,back_digit ha]
  · rw [front_digit ha,← hd_eq];exact bval_le _ _
  · rw [back_digit ha];exact last_le ha

end Diffraction.Optics
