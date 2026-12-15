import Diffraction.Optics.Next

set_option autoImplicit false
noncomputable section
namespace Diffraction.Optics
open Atlas
open Finset Routing

open Enumeration Enumeration.Manifest Enumeration.Grid


/-! Recovering unknown middle digits. At each stage u and v are the
already assigned contributions to the two readings. Only one or two
branches can agree with the next residual digit. -/

variable {n a i w u v t k y : ℕ} {f : Consumer}

theorem choice {l r : ℕ} (hl : l ≤ 1) (hr : r ≤ 1) (go : ℕ → ℕ → Bool)
    (e : (if l+r == 0 then go 0 0
          else if l+r == 1 then go 0 1 && go 1 0
          else if l+r == 2 then go 1 1 else true) = true) :
    go l r = true := by
  rcases (show l=0 ∨ l=1 by omega) with rfl|rfl <;>
    rcases (show r=0 ∨ r=1 by omega) with rfl|rfl
  · exact e
  · exact (Bool.and_eq_true _ _ |>.mp (show (go 0 1 && go 1 0) = true from e)).1
  · exact (Bool.and_eq_true _ _ |>.mp (show (go 0 1 && go 1 0) = true from e)).2
  exact e

theorem fill_one (ha : a < 2^1) (hw : w < 2^1)
    (eq : t = (u+4^i*spread 1 a)*(v+4^i*spread 1 (rev 1 a)))
    (cost : wt 1 w a ≤ k) (ok : fill f t 1 i w k u v y = true) :
    f (y+2^i*a) (k-wt 1 w a) = true := by
  have h0 : spread 1 0 = 0 := by decide
  have h1 : spread 1 1 = 1 := by decide
  have r0 : rev 1 0 = 0 := by decide
  have r1 : rev 1 1 = 1 := by decide
  have td : bit (2*i) = 4^i := by rw [bit_eq,four_bit]
  have c0 : wt 1 w 0 = w := by
    rcases (show w=0 ∨ w=1 by omega) with rfl|rfl <;> decide
  have c1 : wt 1 w 1 = 1-w := by
    rcases (show w=0 ∨ w=1 by omega) with rfl|rfl <;> decide
  rcases (show a = 0 ∨ a = 1 by omega) with rfl|rfl
  · simp only [r0,h0,mul_zero,add_zero] at eq
    rw [c0] at cost
    rw [fill,Bool.and_eq_true] at ok
    simpa [eq,not_lt.mpr cost,c0] using ok.1
  simp only [r1,h1,mul_one] at eq
  rw [c1] at cost
  rw [fill,Bool.and_eq_true] at ok
  simpa [td,eq,not_lt.mpr cost,c1,bit_eq,four_bit] using ok.2

theorem fill_ok {n a i w u v t k y : ℕ} (ha : a < 2^n) (hw : w < 2^n) (hi : 0 < i)
    (hu : u%4 = 1) (hv : v%4 = 1)
    (eq : t = (u+4^i*spread n a)*(v+4^i*spread n (rev n a)))
    (cost : wt n w a ≤ k) (ok : fill f t n i w k u v y = true) :
    f (y+2^i*a) (k-wt n w a) = true := by
  match n with
  | 0 =>
    have za : a = 0 := by omega
    subst a
    have h : t = u*v := by simpa [spread,total] using eq
    simpa [fill,h,wt,mass,total] using ok
  | 1 => exact fill_one ha hw eq cost ok
  | n+2 =>
    let l := a &&& 1
    let r := a >>> (n+1)
    have hl : l ≤ 1 := by rw [show l = bval a 0 by rw [hd_eq]];exact bval_le _ _
    have hr : r ≤ 1 := last_le ha
    have digit : ((t-u*v) >>> (2*i)) &&& 3 = l+r := eq.symm ▸ next_digit hi hu hv ha
    rw [fill,digit] at ok
    have step := choice hl hr (fun a b =>
      let fee := toll n w a b
      fee > k || fill f t n (i+1) (middle n w) (k-fee)
        (addEnds u (2*i) (2*(i+n+1)) a b)
        (addEnds v (2*i) (2*(i+n+1)) b a)
        (addEnds y i (i+n+1) a b)) ok
    rw [wt_pair hw ha] at cost ⊢
    have fee : toll n w l r ≤ k := by unfold l r;omega
    simp only [gt_iff_lt,not_lt.mpr fee,decide_false,Bool.false_or] at step
    rw [put_binary y i n a,Nat.sub_add_eq]
    refine fill_ok (n:=n) (a:=middle n a) (w:=middle n w)
      (i:=i+1) (u:=addEnds u (2*i) (2*(i+n+1)) l r)
      (v:=addEnds v (2*i) (2*(i+n+1)) r l)
      (t:=t) (low_small n (a >>> 1)) (low_small n (w >>> 1)) (by omega)
      (assigned_one hi hu _ _ _) (assigned_one hi hv _ _ _) ?_ (by omega) step
    rw [eq,forward_pair ha,backward_pair ha,put_inside,put_inside]
termination_by n

end Diffraction.Optics
