import Diffraction.Optics.Seek
import Diffraction.Optics.Pairing

set_option autoImplicit false
noncomputable section
namespace Diffraction.Optics
open Atlas
open Finset Routing

open Enumeration Enumeration.Manifest Enumeration.Grid


/-! Reduction to one common integer multiplier via Euclid's lemma.
The low-bit residue classes split costly calculations into bounded
kernel decisions. All residues are quantified over in the proof. -/

variable {r s c d n p q x y a b k l w : ℕ} {f : Consumer}

theorem reduced_aux (cp : r.Coprime s) (pos : 0 < r) (eq : c*s = d*r) :
    ∃ t, c = r*t ∧ d = s*t := by
  obtain ⟨t,et⟩ := cp.dvd_of_dvd_mul_right
    (show r ∣ c*s by rw [eq]; exact dvd_mul_left _ _)
  refine ⟨t,et,?_⟩
  apply Nat.mul_left_cancel pos
  nlinarith only [eq,congrArg (fun z : ℕ => z*s) et]

theorem multiplier (ep : p ≠ 0 ∨ q ≠ 0) (eq : c*p = d*q)
    (hc : c < 2^n) (hd : d < 2^n) :
    let g := Nat.gcd p q
    let r := q / g
    let s := p / g
    ∃ t, c = r*t ∧ d = s*t ∧ t < 2^n ∧ t ≤ (bit n - 1)/max r s := by
  let g := Nat.gcd p q
  have gp : 0 < g :=
    ep.elim (fun h => Nat.gcd_pos_of_pos_left q (Nat.pos_of_ne_zero h))
      (fun h => Nat.gcd_pos_of_pos_right p (Nat.pos_of_ne_zero h))
  let r := q/g
  let s := p/g
  have a : g*r = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right p q)
  have b : g*s = p := Nat.mul_div_cancel' (Nat.gcd_dvd_left p q)
  have cp : s.Coprime r := Nat.coprime_div_gcd_div_gcd gp
  have e : c*s = d*r := by
    apply Nat.mul_left_cancel gp
    rw [mul_left_comm g c,mul_left_comm g d,b,a,eq]
  have nz : 0 < s ∨ 0 < r := by
    by_contra! H
    rw [Nat.eq_zero_of_le_zero H.2,mul_zero] at a
    rw [Nat.eq_zero_of_le_zero H.1,mul_zero] at b
    exact ep.elim (fun h => h b.symm) (fun h => h a.symm)
  have e' : ∃ t, c = r*t ∧ d = s*t := by
    rcases nz.symm with h|h
    · exact reduced_aux cp.symm h e
    obtain ⟨t,x,y⟩ := reduced_aux cp h e.symm
    exact ⟨t,y,x⟩
  obtain ⟨t,u,v⟩ := e'
  have pos : 0 < max r s := by omega
  have bound : t * max r s < 2^n := by
    rw [mul_comm]
    rcases max_choice r s with h|h
    · rwa [h,← u]
    rwa [h,← v]
  exact ⟨t,u,v,(Nat.le_mul_of_pos_right _ pos).trans_lt bound,
    (Nat.le_div_iff_mul_le pos).mpr (by rw [bit_eq];omega)⟩

theorem seek_from (hw : w ≤ n) (hc : c < 2^n) (hd : d < 2^n)
    (hx : x < 2^n) (hy : y < 2^n)
    (hc' : wt n c x ≤ k) (hd' : wt n d y ≤ l)
    {top t : ℕ} (ht : t < 2^n) (bound : t ≤ top)
    (rc : c = r*t) (sd : d = s*t)
    (ok : ∀ first < 2^w, let e := wt w (r*first) x
                          let h := wt w (s*first) y
                          (first > top || e > k || h > l ||
                           seek f r s x y top (n-w) w first (k-e) (l-h)) = true) :
    f c d = true := by
  subst c d
  have wt_mod (a b : ℕ) : wt w (a*low w t) b = wt w (a*t) b := by
    rw [wt_sum,wt_sum]
    apply sum_congr rfl
    intro i hi
    have e : low w (a*low w t) = low w (a*t) := by simp only [low,Nat.mul_mod_mod]
    have at_i := mem_range.mp hi
    rw [← low_at at_i (a*low w t),e,low_at at_i]
  have p := ok _ (low_small w t)
  have t0 : low w t ≤ top := (Nat.mod_le _ _).trans bound
  have c0 := (wt_more hw _ _).trans hc'
  have d0 := (wt_more hw _ _).trans hd'
  simp only [wt_mod,gt_iff_lt,not_lt.mpr t0,not_lt.mpr c0,not_lt.mpr d0,
    decide_false,Bool.false_or] at p
  have q : w + (n-w) = n := Nat.add_sub_of_le hw
  refine seek_ok (i:=w) (n:=n-w) ?_ bound ?_ ?_ ?_ ?_ ?_ ?_ p <;> rw [q] <;> omega

theorem solve_ok (hw : w ≤ n) (hc : c < 2^n) (hd : d < 2^n)
    (hx : x < 2^n) (hy : y < 2^n)
    (kc : wt n c x ≤ k) (ld : wt n d y ≤ l)
    (alignment : Aligned n a c b d)
    (ok : ∀ first < 2^w, solve f n a b x y k l w first = true) : f c d = true := by
  simp only [solve,Bool.and_eq_true] at ok
  have nz := (ok 0 (by positivity)).1
  simp only [Bool.or_eq_true,bne_iff_ne] at nz
  obtain ⟨t,u,v,e,bound⟩ := multiplier nz alignment.inner hc hd
  have out := seek_from hw hc hd hx hy kc ld e bound u v
    (f:=fun u v => a*rev n u != b*rev n v || f u v) (fun first l => (ok first l).2)
  simpa [alignment.outer] using out

end Diffraction.Optics
