import Diffraction.Optics.Fill

set_option autoImplicit false
noncomputable section
namespace Diffraction.Optics
open Atlas
open Finset Routing

open Enumeration Enumeration.Manifest Enumeration.Grid


/-! Normalizing by dropping exterior zeroes never loses a candidate,
including a shifted word, a single point, or the empty layer. -/

variable {n a w k t : ℕ} {f : Consumer}

theorem start_ok (ha : a < 2^(n+2)) (hw : w < 2^(n+2))
    (left : a &&& 1 = 1) (right : a >>> (n+1) = 1)
    (eq : t = profile (n+2) a) (cost : wt (n+2) w a ≤ k)
    (ok : start f t n w k = true) : f a (k-wt (n+2) w a) = true := by
  rw [wt_pair hw ha,left,right] at cost ⊢
  have fee : toll n w 1 1 ≤ k := by omega
  simp only [start,gt_iff_lt,not_lt.mpr fee,decide_false,Bool.false_or] at ok
  have unit : (1 + bit (2*(n+1))) % 4 = 1 := by
    rw [bit_eq,four_bit,Nat.add_mod,four_multiple (by omega)]
  have e : a = 1 + bit (n+1) + 2^1*middle n a := by
    have q := word_pair n a
    rw [left,right,one_mul] at q
    rw [bit_eq,pow_one];omega
  conv => lhs; arg 1; rw [e]
  rw [Nat.sub_add_eq]
  refine fill_ok (n:=n) (a:=middle n a) (w:=middle n w)
    (low_small n (a >>> 1)) (low_small n (w >>> 1)) (by decide : 0 < 1)
    unit unit ?_ (by omega) ok
  rw [eq,profile,forward_pair ha,backward_pair ha,left,right,bit_eq,four_bit]
  ring

theorem trim_ok {n a w k t off : ℕ} {allow : Bool}
    (ha : a < 2^n) (hw : w < 2^n) (c : allow = true ∨ a &&& 1 = 1)
    (eq : t = profile n a) (cost : wt n w a ≤ k)
    (ok : trim f n t w k off allow = true) :
    f (a <<< off) (k-wt n w a) = true := by
  match n with
  | 0 =>
    have h : a = 0 := by omega
    subst a
    have z : t = 0 := by simpa [profile,spread,total] using eq
    simpa [trim,z,wt,mass,total] using ok
  | n+1 =>
    have md : t &&& 3 = (a &&& 1)*(a >>> n) := by
      rw [eq,show 3 = (2:ℕ)^2 - 1 by decide,Nat.and_two_pow_sub_one_eq_mod]
      exact outer_digit ha
    rw [trim,md] at ok
    have first : a &&& 1 ≤ 1 := by rw [← hd_eq]; exact bval_le _ _
    have last := last_le ha
    by_cases zero : a &&& 1 = 0
    · have al := c.resolve_right (by omega)
      simp only [zero,zero_mul,beq_self_eq_true,↓reduceIte,al,Bool.not_true,
        Bool.false_or,Bool.and_eq_true] at ok
      rw [wt_low,zero,Nat.xor_zero] at cost ⊢
      have paid : w &&& 1 ≤ k := by omega
      have value : t >>> 2 = profile n (a >>> 1) := by
        rw [eq,drop_low n a zero,Nat.shiftRight_eq_div_pow,
          show (2:ℕ)^2 = 4 by decide,Nat.mul_div_cancel_left _ (by decide)]
      have out := trim_ok (a:=a >>> 1) (w:=w >>> 1) (off:=off+1)
        (k:=k-(w &&& 1)) (allow:=true) (tl_small ha) (tl_small hw) (.inl rfl)
        value (by omega) (by simpa only [gt_iff_lt,not_lt.mpr paid,decide_false,
          Bool.false_or] using ok.1)
      have sh : (a >>> 1) <<< (off+1) = a <<< off := by
        have p := word_low a
        rw [zero,zero_add] at p
        rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,pow_succ]
        nlinarith only [congrArg (fun z : ℕ => z*2^off) p]
      rw [sh] at out
      rw [Nat.sub_add_eq]
      exact out
    have left : a &&& 1 = 1 := by omega
    by_cases z : a >>> n = 0
    · simp only [z,mul_zero,beq_self_eq_true,↓reduceIte,Bool.and_eq_true] at ok
      rw [wt_high hw ha,z,Nat.xor_zero] at cost ⊢
      have paid : w >>> n ≤ k := by omega
      have lo : low n a = a := by simpa [z] using (word_high n a).symm
      have value : t >>> 2 = profile n a := by
        rw [eq,drop_high ha z,lo,Nat.shiftRight_eq_div_pow,
          show (2:ℕ)^2 = 4 by decide,Nat.mul_div_cancel_left _ (by decide)]
      rw [lo] at cost ⊢
      rw [add_comm (wt n _ _),Nat.sub_add_eq]
      exact trim_ok (a:=a) (w:=low n w) (off:=off)
        (k:=k-(w >>> n)) (allow:=false) (lo ▸ low_small n a) (low_small n w) (.inr left)
        value (by omega) (by simpa only [gt_iff_lt,not_lt.mpr paid,decide_false,
          Bool.false_or] using ok.2)
    have right : a >>> n = 1 := Nat.le_antisymm last (Nat.pos_of_ne_zero z)
    rw [left,right,one_mul,if_neg (by decide)] at ok
    cases n with
    | zero =>
      have q : a = 1 := by simpa using right
      subst a
      have c1 : wt 1 w 1 = 1-w := by
        rcases (show w=0 ∨ w=1 by omega) with rfl|rfl <;> decide
      have h1 : t = 1 := eq.trans (by decide)
      rw [c1] at cost ⊢
      simpa [bit,h1,not_lt.mpr cost] using ok
    | succ n =>
      rw [if_neg (by simp)] at ok
      exact start_ok (f:=fun m e => f (m <<< off) e) ha hw left right eq cost ok
termination_by n

end Diffraction.Optics
