import Diffraction.Family.Filter
import Mathlib.Tactic.Linarith

/-! Arithmetic reduction for the finite width test. There are at most
three possibilities for the smaller exterior population minus the number
of empty columns. The other population is determined by the product. -/

set_option autoImplicit false
namespace Diffraction.Family.Packed

structure Profile (w g t a c : ℕ) : Prop where
  gpos : 0 < g
  gsmall : g ≤ 11
  wlow : 7*g+2 ≤ w
  whigh : w ≤ 7*g+5
  cases : t=2 ∨ (t=3 ∧ (w=7*g+5 ∨ ((g=6 ∨ g=7) ∧ w=7*g+4))) ∨
    (t=4 ∧ (g=10 ∨ g=11) ∧ w=7*g+5)
  pair : sizes t w g a c

def allBelow (k : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => k n && allBelow k n

theorem allBelow_ok {k : ℕ → Bool} {n i : ℕ} (h : allBelow k n) (hi : i < n) : k i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allBelow, Bool.and_eq_true] at h
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with e | e
    · exact ih h.2 e
    · exact e ▸ h.1

def examine (g w e a : ℕ) :=
  let c := e*(w-e)/a
  if (2*e ≤ w) && (a*c == e*(w-e)) && (a+c+2*g ≤ w) then
    allBelow (fun k =>
      let t := w-(a+c+2*g)+2*k
      if 2 ≤ t then
        ((t == 2) || ((t == 3) && ((w == 7*g+5) ||
          (((g == 6) || (g == 7)) && (w == 7*g+4)))) ||
          ((t == 4) && ((g == 10) || (g == 11)) && (w == 7*g+5))) &&
          sizes t w g a c
      else true) (e-g+1)
  else true

private def checkProfiles := allBelow (fun i =>
  let g := i+1
  allBelow (fun j =>
    let w := 7*g+2+j
    allBelow (fun s => allBelow (examine g w (g+s)) w) 3) 4) 11

set_option maxHeartbeats 0 in
private theorem checkedProfiles : checkProfiles = true := by decide +kernel

theorem profileN {w g a c e k t : ℕ} (hg : 0 < g) (hg' : g ≤ 11)
    (hw : 7*g+2 ≤ w) (hw' : w ≤ 7*g+5) (he : 2*e ≤ w) (he' : e ≤ g+2)
    (hk : g+k ≤ e) (hprod : a*c=e*(w-e)) (hsize : a+c+2*g ≤ w)
    (ht : t = w-(a+c+2*g)+2*k) (ht' : 2 ≤ t) : Profile w g t a c := by
  have ha : 0 < a := by
    have pos : 0 < e*(w-e) := Nat.mul_pos (by omega) (by omega)
    rw [← hprod] at pos
    exact Nat.pos_of_ne_zero (by intro z; simp [z] at pos)
  have h := allBelow_ok checkedProfiles (i := g-1) (by omega)
  rw [Nat.sub_add_cancel hg] at h
  have h' := allBelow_ok h (i := w-(7*g+2)) (by omega)
  rw [Nat.add_sub_of_le hw] at h'
  have h'' := allBelow_ok h' (i := e-g) (by omega)
  rw [Nat.add_sub_of_le (by omega : g ≤ e)] at h''
  have e0 := allBelow_ok h'' (i := a) (by omega)
  unfold examine at e0
  rw [← hprod, Nat.mul_div_cancel_left _ ha, if_pos (by simp [he,hsize])] at e0
  have e1 := allBelow_ok e0 (i := k) (by omega)
  rw [← ht, if_pos ht'] at e1
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at e1
  exact ⟨hg, hg', hw, hw', by tauto, e1.2⟩

theorem narrow {w g e a c : ℤ} (hg : 0 < g) (hg' : g ≤ 11) (hw : w ≤ 7*g+5)
    (hpos : 0 ≤ w-4*g-2) (hwidth : 8*g*(g+1) ≤ (w-4*g-2)^2)
    (he : 2*e ≤ w) (prod : a*c=e*(w-e)) (hs : 0 ≤ a+c) (hs' : a+c+2*g ≤ w) :
    7*g+2 ≤ w ∧ e ≤ g+2 := by
  have hw' : 7*g+2 ≤ w := by
    by_contra! hh
    have hu : w-4*g-2 ≤ 3*g-1 := by omega
    nlinarith only [hg, hwidth, mul_nonneg (by omega : 0 ≤ 3*g-1-(w-4*g-2))
      (by omega : 0 ≤ 3*g-1+(w-4*g-2)), mul_le_mul_of_nonneg_right hg' hg.le]
  refine ⟨hw',?_⟩
  by_contra! h
  have lo : g+3 ≤ e := by omega
  nlinarith only [hg, prod, sq_nonneg (a-c), mul_le_mul_of_nonneg_right hg' hg.le,
    mul_nonneg (by omega : 0 ≤ w-2*g-(a+c)) (by omega : 0 ≤ w-2*g+(a+c)),
    mul_nonneg (by omega : 0 ≤ 7*g+5-w) (by omega : 0 ≤ 7*g+5+w-8*g-12),
    mul_nonneg (by omega : 0 ≤ e-(g+3)) (by omega : 0 ≤ w-e-(g+3))]

