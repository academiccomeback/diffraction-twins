import Diffraction.Family.Aligned

/-! Cyclic period obstruction for the two-term case and soundness of the
branch filters. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Family.Packed
open Polynomial

private theorem bar_period (w : ℕ) : bar w * (1+X) = 1+X^w := by
  induction w with
  | zero => simp [bar,CharTwo.add_self_eq_zero]
  | succ w ih =>
    rw [show bar (w+1) = bar w + X^w by simp only [bar,Finset.sum_range_succ], add_mul, ih,
      mul_add, mul_one, ← add_assoc, add_assoc 1, CharTwo.add_self_eq_zero, add_zero, pow_succ]

private theorem noClash {d w : ℕ} {p : F} (hd : 0 < d) (hv : 1+X^d ∣ p*(1+X^w))
    (hc : clash d w (code p)) : False := by
  let z := code p ^^^ (code p <<< (8*w))
  let q := (z >>> (8*d)) ^^^ (z >>> (16*d)) ^^^ (z >>> (24*d))
  simp only [clash, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hq : bounded 84 q := hc.1.1
  obtain ⟨cq,_⟩ := bounded_ok hq
  have hz : code (p*(1+X^w)+unpack q*(1+X^d)) = z ^^^ q ^^^ (q <<< (8*d)) := by
    rw [mul_add p, mul_one, mul_add (unpack q), mul_one, ← add_assoc, code_add, code_add,
      code_add, code_shift, code_shift, cq]
  have hr : 0 < z ^^^ q ^^^ (q <<< (8*d)) ∧ z ^^^ q ^^^ (q <<< (8*d)) < mono d :=
    ⟨hc.1.2,hc.2⟩
  rw [← hz] at hr
  have e : mono d ≤ code ((1:F)+X^d) := by
    rw [mono, Nat.shiftLeft_eq, one_mul]
    exact Nat.ge_two_pow_of_testBit (by simp [code_bit',coeff_add,coeff_one, Nat.ne_of_gt hd])
  have hn : p*(1+X^w)+unpack q*(1+X^d) ≠ 0 := by
    intro he
    simp [he] at hr
  exact larger hn hr.2 e (dvd_add hv (dvd_mul_left _ _))

namespace Aligned
variable {s : State} {u v : F} {w g t : ℕ} (h : Aligned s u v)
include h

private theorem reversed_dvd :
    reflect u.natDegree u ∣ reflect s.d s.u ∧ reflect v.natDegree v ∣ reflect s.e s.v := by
  cases h.shift with
  | left i r a b d e hi =>
    rw [a,b,d,e,refl_shift _ hi]
    exact ⟨dvd_mul_right _ _,dvd_refl _⟩
  | right i r a b d e hi =>
    rw [a,b,d,e,refl_shift _ hi]
    exact ⟨dvd_refl _,dvd_mul_right _ _⟩

theorem period (hs : s.Fits w g t) (hf : sparse u v = 1+X^(u.natDegree+v.natDegree)) :
    1+X^(u.natDegree+v.natDegree) ∣ (u*v)*(1+X^w) := by
  have hsym : sparse u v = reflect u.natDegree u * v := by
    have e := h.sparse_reversed
    rw [sparse, refl_deg h.hv, reflect_reflect, hf, reflect_add,
      reflect_one, reflect_monomial, revAt_le le_rfl, Nat.sub_self, pow_zero, add_comm] at e
    exact hf.trans e.symm
  have hf' := congrArg (reflect (s.d+s.e)) hs.full
  rw [reflect_add, reflect_mul _ _ hs.hx hs.hv, reflect_mul _ _ hs.hu hs.hy, bar_reflect hs.width] at hf'
  rw [← hf, ← bar_period, ← mul_assoc, ← hf', mul_add (u*v)]
  apply dvd_mul_of_dvd_left
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := h.reversed_dvd
  apply dvd_add
  · refine ⟨v * reflect s.d s.x * b, ?_⟩
    rw [hb,sparse]
    ring
  · refine ⟨u * reflect s.e s.y * a, ?_⟩
    rw [ha,hsym]
    ring

theorem widthTest (hs : s.Fits w g t)
    (ht : testWidth t u.natDegree v.natDegree (code u) (code v) g w) :
    matchRows w g s.rows := by
  have hd := h.degrees
  have hw := hs.width
  have hw' := hs.bound
  rw [testWidth, if_pos (by omega), ← code_bar] at ht
  apply hs.checkedRows
  cases h.shift with
  | left i r a b d e hi =>
    rw [a,b,d,e]
    rw [show w-1-(u.natDegree+v.natDegree)=r by omega] at ht
    have hr := hs.full
    rw [a,b,mul_comm _ s.y] at hr
    exact joint_left (by omega) (by omega) rfl rfl (d ▸ hs.hx) (e ▸ hs.hy) h.hu h.hv hr hi ht
  | right i r a b d e hi =>
    rw [a,b,d,e]
    rw [show w-1-(u.natDegree+v.natDegree)=r by omega] at ht
    have hr := hs.full
    rw [a,b,mul_comm _ s.y] at hr
    exact joint_right (by omega) (by omega) rfl rfl (d ▸ hs.hx) (e ▸ hs.hy) h.hu h.hv hr hi ht

theorem filtered (hs : s.Fits w g t)
    (hc : t = 2 → sparse u v = 1+X^(u.natDegree+v.natDegree))
    (ht : testFactors t u.natDegree v.natDegree (code u) (code v)) :
    matchRows w g s.rows := by
  have hd := h.degrees
  have hw := hs.width
  have hw' := hs.bound
  have hn := h.first_weight
  rw [hs.oddP] at hn
  have hg := hs.profile.gpos
  have hg' := hs.profile.gsmall
  have hw₁ := hs.profile.wlow
  have hw₂ := hs.profile.whigh
  have hh : wt (mul (code u) (code v)) = 4*g+t := by
    rw [← code_mul _ _ (by omega), code_wt _ (natDegree_mul_le.trans_lt (by omega))]
    exact h.weights.1.symm.trans hs.oddP
  unfold testFactors at ht
  simp only [hh, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by decide : 0 < 4),
    if_pos (show ((decide (0 < g) && decide (g ≤ 11)) && (4*g+t == 4*g+t)) = true by
      simp [hg,hg'])] at ht
  rcases hs.profile.cases with ht₂ | ⟨ht₃,h₃⟩ | ⟨ht₄,h₄,hw₄⟩
  · have hd' : 0 < u.natDegree+v.natDegree := by omega
    simp only [ht₂, beq_self_eq_true, if_true, Bool.and_eq_true] at ht
    have he : cycleTest (u.natDegree+v.natDegree) w (mul (code u) (code v)) := by
      rcases (show w=7*g+2 ∨ w=7*g+3 ∨ w=7*g+4 ∨ w=7*g+5 by omega) with e|e|e|e
      · exact e.symm ▸ ht.1.1.1
      · exact e.symm ▸ ht.1.1.2
      · exact e.symm ▸ ht.1.2
      · exact e.symm ▸ ht.2
    rw [cycleTest, if_pos (by omega), ← code_mul _ _ (by omega)] at he
    exact (noClash hd' (h.period hs (hc ht₂)) he).elim
  · apply h.widthTest hs
    subst t
    simp only [show ((3:ℕ) == 2) = false by rfl, Bool.false_eq_true, if_false,
      beq_self_eq_true, if_true, Bool.and_eq_true] at ht
    rcases h₃ with e | ⟨h₃,e⟩
    · rw [e]; exact ht.1
    · rw [e]; rcases h₃ with f|f <;> subst g <;> simpa using ht.2
  · apply h.widthTest hs
    subst t
    rw [hw₄]
    rcases h₄ with f|f <;> subst g <;> simpa using ht

theorem record {j k : ℕ} (hs : s.Fits w g t)
    (hc : t = 2 → sparse u v = 1+X^(u.natDegree+v.natDegree))
    (he : code (sparse u v) = target t (u.natDegree+v.natDegree) j k)
    (hr : Recorded t (u.natDegree+v.natDegree) j k) : matchRows w g s.rows := by
  obtain ⟨l,hl⟩ := hr
  rw [← he,sparse] at hl
  have e := allSplits_ok hl
  rw [refl_deg h.hv,reflect_reflect] at e
  exact h.filtered hs hc e

