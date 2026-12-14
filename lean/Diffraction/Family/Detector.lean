import Diffraction.Family.Construction
import Diffraction.Fault

/-! The quarter-turn detector. Odd repetitions give either the displayed
pair of coordinates or the same pair in the opposite order. Every single
toggle changes exactly one coordinate by one in absolute value. -/

set_option autoImplicit false
noncomputable section
namespace Diffraction.Family
open General Finset Complex

def toggle (p : XY) (x y : ℕ) : XY :=
  p + dot x y (if atXY p x y = 1 then -1 else 1)

theorem toggle_at {p : XY} (hp : Binary p) (x y : ℕ) (i j : ℤ) :
    atXY (toggle p x y) i j =
      if (x:ℤ) = i ∧ (y:ℤ) = j then 1 - atXY p i j else atXY p i j := by
  rw [toggle, atXY_add, dot_at]
  by_cases h : (x:ℤ) = i ∧ (y:ℤ) = j
  · obtain ⟨rfl,rfl⟩ := h
    rcases hp x y with h | h <;> simp [h]
  · simp [h]

theorem toggle_binary {p : XY} (hp : Binary p) (x y : ℕ) : Binary (toggle p x y) := by
  intro i j
  rw [toggle_at hp]
  rcases hp i j with he | he <;> rw [he] <;> split <;> simp

theorem eval_Y_quarter : fourierEval 0 (1/4) Ycell = I := by
  change amplitude (dot 0 1 1) 0 (1/4) = I
  rw [amplitude_dot, Int.cast_one, one_mul]
  refine Eq.trans ?_ Complex.exp_pi_div_two_mul_I
  congr 1
  push_cast
  ring

private theorem quarter_period (n : ℕ) : I^n = I^(n%4) := by
  conv => lhs; rw [← Nat.mod_add_div n 4]
  rw [pow_add, pow_mul, I_pow_four, one_pow, mul_one]

private theorem odd_stack {r : ℕ} (hr : Odd r) :
    (I^r = I ∧ ∑ j ∈ range r, I^j = 1) ∨ (I^r = -I ∧ ∑ j ∈ range r, I^j = I) := by
  have h := Nat.odd_iff.mp hr
  have nz : I - 1 ≠ 0 := by
    intro e
    have := congrArg Complex.re (sub_eq_zero.mp e)
    simp at this
  rcases show r%4 = 1 ∨ r%4 = 3 by omega with hm | hm
  · have hp : I^r = I := by rw [quarter_period, hm, pow_one]
    left
    refine ⟨hp,mul_right_cancel₀ nz ?_⟩
    rw [geom_sum_mul,hp,one_mul]
  · have hp : I^r = -I := by rw [quarter_period, hm, I_pow_three]
    right
    refine ⟨hp,mul_right_cancel₀ nz ?_⟩
    rw [geom_sum_mul,hp,mul_sub,← sq,I_sq]
    ring

private def oriented (a b : ℤ) (z : ℂ) : Prop :=
  z = (a:ℂ) + (b:ℂ)*I ∨ z = (b:ℂ) + (a:ℂ)*I

private theorem odd_wave {r : ℕ} (hr : Odd r) (a b c : ℤ) :
    oriented (a-c) b (((a:ℂ) + I^r*b + (I^r)^2*c) * (∑ j ∈ range r, I^j)) := by
  rcases odd_stack hr with ⟨hp,hs⟩ | ⟨hp,hs⟩
  · left
    rw [hp,hs,I_sq,Int.cast_sub]
    ring
  · right
    rw [hp,hs,neg_sq,I_sq,Int.cast_sub]
    linear_combination -(b:ℂ) * Complex.I_sq

private theorem wave_A {r : ℕ} (hr : Odd r) (s : ℕ) :
    oriented s (7*(s:ℤ)+5) (amplitude (A r s) 0 (1/4)) := by
  have h := odd_wave hr (3*s+2) (7*s+5) (2*s+2)
  rw [show 3*(s:ℤ)+2-(2*s+2) = s by omega] at h
  rw [amplitude, eval_A _ (eval_X _), eval_Y_quarter]
  push_cast at h
  exact h

private theorem wave_B {r : ℕ} (hr : Odd r) (s : ℕ) :
    oriented (5*(s:ℤ)+3) (5*(s:ℤ)+4) (amplitude (B r s) 0 (1/4)) := by
  have h := odd_wave hr (6*s+4) (5*s+4) (s+1)
  rw [show 6*(s:ℤ)+4-(s+1) = 5*s+3 by omega] at h
  rw [amplitude, eval_B _ (eval_X _), eval_Y_quarter]
  push_cast at h
  exact h

private theorem oriented_power {z : ℂ} {a b : ℤ} (h : oriented a b z) :
    ‖z‖^2 = ((a^2 + b^2 : ℤ) : ℝ) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  rcases h with rfl | rfl <;> simp [sq, add_comm]

private def unitStep (u v : ℤ) : Prop :=
  (u = 0 ∧ (v = 1 ∨ v = -1)) ∨ (v = 0 ∧ (u = 1 ∨ u = -1))

private theorem unit_coordinates {z : ℂ} (h : z = 1 ∨ z = -1 ∨ z = I ∨ z = -I) :
    ∃ u v : ℤ, unitStep u v ∧ z = (u:ℂ) + (v:ℂ)*I := by
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨1,0,by simp [unitStep],by simp⟩
  · exact ⟨-1,0,by simp [unitStep],by simp⟩
  · exact ⟨0,1,by simp [unitStep],by simp⟩
  · exact ⟨0,-1,by simp [unitStep],by simp⟩

private theorem site_wave (x y : ℕ) :
    fourierEval 0 (1/4) (dot x y 1) = I^y := by
  have hd : dot x y 1 = Xcell^x * Ycell^y := by
    rw [Xcell_pow,Ycell_pow,dot_mul]
    simp
  rw [hd,map_mul,map_pow,map_pow,eval_X,eval_Y_quarter,one_pow,one_mul]

private theorem edit_wave (p : XY) (x y : ℕ) :
    ∃ u v : ℤ, unitStep u v ∧
      amplitude (toggle p x y) 0 (1/4) = amplitude p 0 (1/4) + ((u:ℂ) + (v:ℂ)*I) := by
  have neg : dot x y (-1) = -dot x y 1 := by
    apply plane_ext
    intro i j
    rw [dot_at,atXY_neg,dot_at]
    split <;> simp
  have h : I^y = 1 ∨ I^y = -1 ∨ I^y = I ∨ I^y = -I := by
    rw [quarter_period]
    rcases show y%4=0 ∨ y%4=1 ∨ y%4=2 ∨ y%4=3 by omega with h | h | h | h <;>
      simp [h,I_pow_three]
  rw [toggle, amplitude, map_add]
  by_cases he : atXY p x y = 1
  · rw [if_pos he, neg, map_neg, site_wave]
    obtain ⟨u,v,huv,ec⟩ := unit_coordinates (z := -(I^y)) (by
      rcases h with h | h | h | h <;> simp [h])
    exact ⟨u,v,huv,congrArg (_ + ·) ec⟩
  · rw [if_neg he, site_wave]
    obtain ⟨u,v,huv,ec⟩ := unit_coordinates h
    exact ⟨u,v,huv,congrArg (_ + ·) ec⟩


private theorem edit_oriented {p : XY} {a b : ℤ}
    (h : oriented a b (amplitude p 0 (1/4))) (x y : ℕ) :
    ∃ u v : ℤ, unitStep u v ∧ oriented (a+u) (b+v) (amplitude (toggle p x y) 0 (1/4)) := by
  obtain ⟨u,v,huv,he⟩ := edit_wave p x y
  rw [he]
  rcases h with h | h
  · refine ⟨u,v,huv,Or.inl ?_⟩
    rw [h,Int.cast_add,Int.cast_add]
    ring
  · refine ⟨v,u,huv.symm,Or.inr ?_⟩
    rw [h,Int.cast_add,Int.cast_add]
    ring

private theorem edit_code {p : XY} {a b : ℤ}
    (h : oriented a b (amplitude p 0 (1/4))) (x y : ℕ) :
    ∃ d : ℤ, Fault.codes a b d ∧
      intensity (toggle p x y) 0 (1/4) = ((a^2 + b^2 + 1 + d : ℤ) : ℝ) := by
  obtain ⟨u,v,huv,hp⟩ := edit_oriented h x y
  have hu : u^2+v^2 = 1 := by
    rcases huv with ⟨rfl,rfl|rfl⟩ | ⟨rfl,rfl|rfl⟩ <;> norm_num
  refine ⟨_,Fault.quarter_step hu huv,?_⟩
  rw [intensity, oriented_power hp]
  congr 1
  ring

theorem quarter_clean {r : ℕ} (hr : Odd r) (s : ℕ) :
    intensity (A r s) 0 (1/4) = (s:ℝ)^2 + (7*(s:ℝ)+5)^2 ∧
    intensity (B r s) 0 (1/4) = (s:ℝ)^2 + (7*(s:ℝ)+5)^2 := by
  rw [← intensity_eq_of_corr (homometry r s), and_self,
    intensity, oriented_power (wave_A hr s)]
  push_cast
  rfl

theorem codes_A {r : ℕ} (hr : Odd r) (s x y : ℕ) :
    ∃ d : ℤ, Fault.codes s (7*(s:ℤ)+5) d ∧
      intensity (toggle (A r s) x y) 0 (1/4) =
        (((s:ℤ)^2 + (7*(s:ℤ)+5)^2 + 1 + d : ℤ) : ℝ) :=
  edit_code (wave_A hr s) x y

theorem codes_B {r : ℕ} (hr : Odd r) (s x y : ℕ) :
    ∃ d : ℤ, Fault.codes (5*(s:ℤ)+3) (5*(s:ℤ)+4) d ∧
      intensity (toggle (B r s) x y) 0 (1/4) =
        (((s:ℤ)^2 + (7*(s:ℤ)+5)^2 + 1 + d : ℤ) : ℝ) := by
  rw [Fault.clean_equal]
  exact edit_code (wave_B hr s) x y

/-- The single quarter-turn reading separates every pair of independently
chosen single-site toggles. The bound even holds for nonnegative sites
outside the box. -/
theorem theorem4 (r s : ℕ) (hr : Odd r) (hs : 0 < s) (x y i j : ℕ) :
    4*(s:ℝ)+2 ≤ |intensity (toggle (A r s) x y) 0 (1/4) -
      intensity (toggle (B r s) i j) 0 (1/4)| := by
  obtain ⟨a,ha,ea⟩ := codes_A hr s x y
  obtain ⟨b,hb,eb⟩ := codes_B hr s i j
  have h := (Fault.separation (by omega) ha hb).2
  rw [ea,eb,← Int.cast_sub,add_sub_add_left_eq_sub,le_abs,← Int.cast_neg,
    ← show (((4*(s:ℤ)+2):ℤ):ℝ) = 4*(s:ℝ)+2 by push_cast; rfl,Int.cast_le,Int.cast_le]
  omega

/-- A real-valued observation with error strictly below half the separation
cannot be consistent with single toggles of both sources. -/
theorem quarter_decodes (r s : ℕ) (hr : Odd r) (hs : 0 < s) (z : ℝ) :
    ¬ ((∃ x y, |intensity (toggle (A r s) x y) 0 (1/4) - z| < 2*(s:ℝ)+1) ∧
       (∃ i j, |intensity (toggle (B r s) i j) 0 (1/4) - z| < 2*(s:ℝ)+1)) := by
  rintro ⟨⟨x,y,hx⟩,⟨i,j,hi⟩⟩
  rw [abs_sub_comm] at hi
  have h := (theorem4 r s hr hs x y i j).trans (abs_sub_le _ z _)
  linarith

end Diffraction.Family
