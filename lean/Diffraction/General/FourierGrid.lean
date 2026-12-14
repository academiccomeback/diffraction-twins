import Diffraction.General.FourierBasic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Exact sampling of the continuous intensity

We extract the constant coefficient using a finite grid. For Parseval,
we apply this to a second autocorrelation, whose constant coefficient
is the sum of the coefficient squares of the first difference.
-/

set_option autoImplicit false
noncomputable section
namespace Diffraction.General
open AddMonoidAlgebra Finset
open scoped Real ComplexConjugate

/-- This is the ordered-pair histogram when the coefficients are binary. -/
theorem corr_coefficient (p : XY) (x y : ℤ) :
    atXY (corr p) x y = ∑ i ∈ Columns p, ∑ j ∈ (p.coeff i).coeff.support,
      atXY p i j * atXY p (i-x) (j-y) := by
  simp only [atXY, corr, Columns, coeff_mul_apply_left, Finsupp.sum, coeff_sum,
    Finsupp.finsetSum_apply, turn_coeff, revY_coeff, neg_add, neg_neg, sub_eq_add_neg]

theorem corr_origin (p : XY) : atXY (corr p) 0 0 = energy p := by
  simp only [corr_coefficient, sub_zero, energy, sq]

/-- Frequencies `0, 1/n, …, (n-1)/n` in cycles per lattice spacing. -/
def sample {n : ℕ} (i : Fin n) : ℝ := (i.val : ℝ) / n

/-- Orthogonality of phases in a displacement range with no alias of zero. -/
theorem sum_phase {n : ℕ} (hn : 0 < n) (x : ℤ) (hx : x.natAbs < n) :
    ∑ i : Fin n, phase (sample i) x = if x = 0 then (n : ℂ) else 0 := by
  by_cases h : x = 0
  · simp [h]
  rw [if_neg h]
  have : NeZero n := ⟨hn.ne'⟩
  have hc : (x : ZMod n) ≠ 0 := by
    intro he
    apply h
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      ((ZMod.intCast_zmod_eq_zero_iff_dvd x n).mp he) (by simpa using hx)
  refine Eq.trans ?_ (AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n hc))
  refine Fintype.sum_equiv (ZMod.finEquiv n).toEquiv _ _ fun i => ?_
  have hi : (ZMod.finEquiv n) i = ((i.val : ℤ) : ZMod n) := by
    rw [Int.cast_natCast]
    cases n with
    | zero => omega
    | succ n => exact (Fin.cast_val_eq_self i).symm
  rw [AddChar.mulShift_apply, RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv,
    hi, ← Int.cast_mul, ZMod.stdAddChar_coe, phase, sample]
  push_cast
  ring_nf

/-- A transparent bound on all signed exponents, in either direction. -/
def FourierBand (w h : ℕ) (p : XY) : Prop :=
  ∀ x y, atXY p x y ≠ 0 → x.natAbs < w ∧ y.natAbs < h

variable {w h : ℕ} {p q : XY}

theorem FourierBand.sub (hp : FourierBand w h p) (hq : FourierBand w h q) :
    FourierBand w h (p-q) := by
  intro x y hxy
  by_cases h₁ : atXY p x y = 0
  · apply hq x y
    intro h₂
    apply hxy
    simp only [atXY, coeff_sub, Finsupp.sub_apply] at h₁ h₂ ⊢
    rw [h₁, h₂, sub_zero]
  exact hp x y h₁

theorem FourierBand.corr (hp : FourierBand w h p) :
    FourierBand (2*w-1) (2*h-1) (corr p) := by
  intro x y hxy
  rw [corr_coefficient] at hxy
  obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero hxy
  obtain ⟨j, _, hj⟩ := exists_ne_zero_of_sum_ne_zero hi
  obtain ⟨h₁,h₂⟩ := hp i j (left_ne_zero_of_mul hj)
  obtain ⟨h₃,h₄⟩ := hp (i-x) (j-y) (right_ne_zero_of_mul hj)
  constructor <;> omega

theorem InBox.corr_band (hp : InBox w h p) : FourierBand w h (corr p) := by
  intro x y hxy
  rw [corr_coefficient] at hxy
  obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero hxy
  obtain ⟨j, _, hj⟩ := exists_ne_zero_of_sum_ne_zero hi
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hp i j (left_ne_zero_of_mul hj)
  obtain ⟨h₅,h₆,h₇,h₈⟩ := hp (i-x) (j-y) (right_ne_zero_of_mul hj)
  constructor <;> omega

private theorem sum_axis {n : ℕ} (hn : 0 < n) (s : Finset ℤ) (f : ℤ → ℂ)
    (hs : ∀ x ∈ s, x.natAbs < n) (hf : 0 ∉ s → f 0 = 0) :
    ∑ i : Fin n, ∑ x ∈ s, f x * phase (sample i) x = (n : ℂ) * f 0 := by
  rw [sum_comm]
  simp_rw [← mul_sum]
  rw [sum_eq_single 0]
  · rw [sum_phase hn 0 (by simpa using hn), if_pos rfl, mul_comm]
  · intro x hx hne
    rw [sum_phase hn x (hs x hx), if_neg hne, mul_zero]
  · intro h
    rw [hf h, zero_mul]

theorem exists_fourierBand (p : XY) :
    ∃ w h : ℕ, 1 ≤ w ∧ 1 ≤ h ∧ FourierBand w h p := by
  let rows := fun x => (p.coeff x).coeff.support.sup Int.natAbs
  refine ⟨(Columns p).sup Int.natAbs + 1, (Columns p).sup rows + 1,
    Nat.succ_pos _, Nat.succ_pos _, ?_⟩
  intro x y hxy
  have hx : x ∈ Columns p := by
    apply Finsupp.mem_support_iff.mpr
    intro he
    apply hxy
    rw [atXY, he, coeff_zero]
    rfl
  have hy : y ∈ (p.coeff x).coeff.support := Finsupp.mem_support_iff.mpr hxy
  exact ⟨Nat.lt_succ_of_le (le_sup hx), Nat.lt_succ_of_le ((le_sup hy).trans (le_sup (f := rows) hx))⟩

theorem FourierBand.column (hp : FourierBand w h p) (x : ℤ) (hx : x ∈ Columns p) :
    x.natAbs < w := by
  have hne := Finsupp.mem_support_iff.mp hx
  have hn : (p.coeff x).coeff ≠ 0 := fun he => hne (AddMonoidAlgebra.ext he)
  obtain ⟨y,hy⟩ := Finsupp.ne_iff.mp hn
  exact (hp x y hy).1

/-- Summing an amplitude on the product grid selects its zero coefficient. -/
theorem sum_fourierEval {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hp : FourierBand m n p) :
    ∑ ij : Fin m × Fin n, fourierEval (sample ij.1) (sample ij.2) p =
      (m : ℂ) * n * atXY p 0 0 := by
  rw [Fintype.sum_prod_type_right]
  have outer (v : ℝ) :
      ∑ i : Fin m, fourierEval (sample i) v p = (m : ℂ) * rowEval v (p.coeff 0) := by
    apply sum_axis hm (Columns p) (fun x => rowEval v (p.coeff x)) hp.column
    intro hz
    rw [Finsupp.notMem_support_iff.mp hz, map_zero]
  simp_rw [outer]
  rw [← mul_sum, mul_assoc]
  congr 1
  apply sum_axis hn (p.coeff 0).coeff.support (fun y => (atXY p 0 y : ℂ))
  · exact fun y hy => (hp 0 y (Finsupp.mem_support_iff.mp hy)).2
  · intro hz
    rw [atXY, Finsupp.notMem_support_iff.mp hz, Int.cast_zero]

/-- One representative per signed displacement along each coordinate. -/
abbrev Grid (w h : ℕ) := Fin (2*w-1) × Fin (2*h-1)

/-- The actual powers at the regularly spaced frequencies. -/
def gridIntensity (w h : ℕ) (p : XY) (ij : Grid w h) : ℝ :=
  intensity p (sample ij.1) (sample ij.2)

theorem grid_card (w h : ℕ) :
    Fintype.card (Grid w h) = (2*w-1) * (2*h-1) := by
  simp [Grid]

theorem grid_card_pos (hw : 1 ≤ w) (hh : 1 ≤ h) :
    0 < Fintype.card (Grid w h) := by
  rw [grid_card]
  exact Nat.mul_pos (by omega) (by omega)

/-- Parseval for signed Laurent polynomials, with their exponents centered at zero. -/
theorem sum_gridIntensity (hw : 1 ≤ w) (hh : 1 ≤ h) (hp : FourierBand w h p) :
    ∑ ij, gridIntensity w h p ij = (Fintype.card (Grid w h) : ℝ) * energy p := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, grid_card,
    Complex.ofReal_natCast, Nat.cast_mul, Complex.ofReal_intCast]
  simp only [gridIntensity, ← fourierEval_corr]
  rw [sum_fourierEval (by omega) (by omega) hp.corr, corr_origin]

/-- Squared distance in mean-square units on a finite observation space. -/
def meanSq {ι : Type*} [Fintype ι] (f g : ι → ℝ) : ℝ :=
  (∑ i, (f i - g i)^2) / Fintype.card ι

def rms {ι : Type*} [Fintype ι] (f g : ι → ℝ) : ℝ := √(meanSq f g)

theorem intensity_corr_sub (p q : XY) (u v : ℝ) :
    intensity (corr p - corr q) u v = (intensity p u v - intensity q u v)^2 := by
  unfold intensity amplitude
  rw [map_sub, fourierEval_corr, fourierEval_corr, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rfl

/-- On the padded grid, the mean squared error between actual intensities
is exactly the integer energy of the autocorrelation difference. -/
theorem grid_parseval (hw : 1 ≤ w) (hh : 1 ≤ h) (hp : InBox w h p) (hq : InBox w h q) :
    meanSq (gridIntensity w h p) (gridIntensity w h q) =
      (energy (corr p - corr q) : ℝ) := by
  have hc : (Fintype.card (Grid w h) : ℝ) ≠ 0 := by
    exact_mod_cast (grid_card_pos hw hh).ne'
  rw [meanSq, div_eq_iff hc, mul_comm (_ : ℝ),
    ← sum_gridIntensity hw hh (hp.corr_band.sub hq.corr_band)]
  exact sum_congr rfl fun _ _ => (intensity_corr_sub _ _ _ _).symm

theorem grid_separation (hw : 1 ≤ w) (hh : 1 ≤ h) (hp : InBox w h p) (hq : InBox w h q)
    {k : ℕ} (he : 2*(k:ℤ)^2 < energy (corr p - corr q)) :
    √2 * k < rms (gridIntensity w h p) (gridIntensity w h q) := by
  rw [rms, grid_parseval hw hh hp hq, Real.lt_sqrt (by positivity), mul_pow,
    Real.sq_sqrt (by norm_num)]
  exact_mod_cast he

private theorem zero_energy (hz : energy p = 0) : p = 0 := by
  apply plane_ext
  intro x y
  by_contra he
  apply ne_of_gt _ hz
  refine sum_pos' (fun i _ => sum_nonneg fun j _ => sq_nonneg _) ?_
  have hne : atXY p x y ≠ 0 := he
  have hx : x ∈ Columns p := by
    apply Finsupp.mem_support_iff.mpr
    intro e
    apply hne
    rw [atXY, e, coeff_zero]
    rfl
  exact ⟨x, hx, sum_pos' (fun j _ => sq_nonneg _)
    ⟨y, Finsupp.mem_support_iff.mpr hne, sq_pos_of_ne_zero hne⟩⟩

/-- Equality at every real frequency is equivalent to equality of the exact
autocorrelations. This holds for arbitrary signed Laurent polynomials. -/
theorem intensity_eq_iff :
    (∀ u v, intensity p u v = intensity q u v) ↔ corr p = corr q := by
  refine ⟨fun he => ?_, intensity_eq_of_corr⟩
  obtain ⟨w,h,hw,hh,hp⟩ := exists_fourierBand (corr p - corr q)
  have hzero := sum_gridIntensity hw hh hp
  simp only [gridIntensity, intensity_corr_sub, he, sub_self, zero_pow (by decide : 2 ≠ 0),
    sum_const_zero] at hzero
  have hc : (Fintype.card (Grid w h) : ℝ) ≠ 0 := by
    exact_mod_cast (grid_card_pos hw hh).ne'
  apply sub_eq_zero.mp
  apply zero_energy
  exact_mod_cast (mul_eq_zero.mp hzero.symm).resolve_left hc

end Diffraction.General
