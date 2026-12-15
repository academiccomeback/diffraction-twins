import Diffraction.Recovery.ShotFixed

/-!
# A kernel checker for conditional error probabilities

The bounds include rounding at every recurrence step and both infinite
tails. The common factor multiplying the probabilities cancels when
forming their ratio. All certificate tests use natural numbers alone.
-/

set_option autoImplicit false
namespace Diffraction.Recovery.Shot

structure Totals where
  mass : ℕ
  bad : ℕ
  slack : ℕ

def totals (p : ℕ → Bool) (m n : ℕ) : Totals :=
  let a := Dir.down.scan p m n
  let b := Dir.up.scan p m n
  ⟨Q+a.mass+b.mass,(if p m then Q else 0)+a.bad+b.bad,
    2*n^2 + m*(a.last+n+(b.last+n))⟩

def Totals.check (r : Totals) (l u d : ℕ) : Bool :=
  (l == 0 || l*(r.mass+r.slack) < r.bad*d) && (r.bad+r.slack)*d < u*r.mass

def check (p : ℕ → Bool) (m n l u d : ℕ) : Bool :=
  (0 < n && n ≤ m && 0 < d) && (totals p m n).check l u d

noncomputable section

variable {f : ℕ → ℝ} {m n l u d a b c x y : ℕ} {S : ℝ} {p : ℕ → Bool}

theorem Law.enclosure (h : Law m f) (hn : n ≤ m) (hn' : 0 < n)
    (hs : HasSum (restrict p f) S)
    (hl : Encloses x n (f (m-n))) (hr : Encloses y n (f (m+n)))
    (ha : restrict p f m = a)
    (hb : Encloses b (n^2) (Dir.down.side m n (restrict p f)))
    (hc : Encloses c (n^2) (Dir.up.side m n (restrict p f))) :
    Encloses (a+b+c) (2*n^2 + m*(x+n+(y+n))) S := by
  obtain ⟨i,j⟩ := h.bound hn hn' hs
  unfold window at i j
  rw [ha] at i j
  have e := mul_le_mul_of_nonneg_left (add_le_add hl.2 hr.2) (Nat.cast_nonneg (α := ℝ) m)
  unfold Encloses at *
  push_cast at *
  constructor <;> linarith

def scale (m : ℕ) := (Q:ℝ) / pmf m m
def scaled (m : ℕ) (n : ℕ) := scale m * pmf m n

theorem scale_pos (hm : 0 < m) : 0 < scale m :=
  div_pos (by exact_mod_cast (show 0 < Q by decide)) (pmf_pos (by exact_mod_cast hm) _)

theorem scaled_law (hm : 0 < m) : Law m (scaled m) := by
  refine ⟨fun n => mul_nonneg (scale_pos hm).le (pmf_nonneg (Nat.cast_nonneg _) n),?_⟩
  intro n
  unfold scaled
  rw [mul_left_comm,recurrence,mul_left_comm]

theorem scaled_mode (hm : 0 < m) : scaled m m = Q :=
  div_mul_cancel₀ _ (pmf_pos (by exact_mod_cast hm : 0 < (m:ℝ)) m).ne'

theorem scaled_sum (m : ℕ) (p : ℕ → Bool) :
    HasSum (restrict p (scaled m)) (scale m * chance m p) := by
  convert! (chance_sum (Nat.cast_nonneg m) p).mul_left (scale m) using 1
  ext n
  simp only [restrict, scaled,mul_ite,mul_zero]

theorem totals_enclose (p : ℕ → Bool) (hn : n ≤ m) (hn' : 0 < n) :
    let r := totals p m n
    Encloses r.mass r.slack (scale m) ∧
    Encloses r.bad r.slack (scale m * chance m p) := by
  have hm := hn'.trans_le hn
  have h := scaled_law hm
  have h0 := scaled_mode hm
  obtain ⟨hl,hlm,hle⟩ := h.scan h0 hm .down p hn
  obtain ⟨hr,hrm,hre⟩ := h.scan h0 hm .up p hn
  constructor
  · have hs := scaled_sum m (fun _ => true)
    rw [chance_true,mul_one] at hs
    exact h.enclosure hn hn' hs hl hr h0 hlm hrm
  · refine h.enclosure hn hn' (scaled_sum m p) hl hr ?_ hle hre
    simp [restrict,h0]

def Interval (l u d : ℕ) (z : ℝ) : Prop :=
  (l = 0 ∨ (l:ℝ)/d < z) ∧ z < (u:ℝ)/d

theorem Totals.correct {r : Totals} {s z : ℝ} (hd : 0 < d) (hs : 0 < s)
    (hm : Encloses r.mass r.slack s) (he : Encloses r.bad r.slack (s*z))
    (hc : r.check l u d) : Interval l u d z := by
  simp only [Totals.check,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at hc
  have h : 0 < (d:ℝ) := by exact_mod_cast hd
  constructor
  · rcases hc.1 with rfl | hl
    · exact .inl rfl
    right
    rw [div_lt_iff₀ h]
    apply (mul_lt_mul_iff_right₀ hs).mp
    have hl' : (l:ℝ)*(r.mass+r.slack) < r.bad*d := by exact_mod_cast hl
    linarith [mul_le_mul_of_nonneg_left hm.2 (Nat.cast_nonneg (α := ℝ) l),
      mul_le_mul_of_nonneg_right he.1 h.le]
  rw [lt_div_iff₀ h]
  apply (mul_lt_mul_iff_right₀ hs).mp
  have hu' : ((r.bad:ℝ)+r.slack)*d < u*r.mass := by exact_mod_cast hc.2
  linarith [mul_le_mul_of_nonneg_left hm.1 (Nat.cast_nonneg (α := ℝ) u),
    mul_le_mul_of_nonneg_right he.2 h.le]

theorem check_correct (hc : check p m n l u d) : Interval l u d (chance m p) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hn',hn⟩,hd⟩,he⟩ := hc
  obtain ⟨hm,hb⟩ := totals_enclose p hn hn'
  exact Totals.correct hd (scale_pos (hn'.trans_le hn)) hm hb he

end
end Diffraction.Recovery.Shot

