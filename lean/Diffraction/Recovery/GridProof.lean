import Diffraction.Recovery.FEMDual
import Diffraction.Recovery.GridCheck

/-!
# Mathematical interpretation of the integer field certificates

A successful strip tree gives one common array of nodes across all rows.
The decoded squared differences are exactly the four terms in the physical
energy, after the single stated rational scaling.
-/

set_option autoImplicit false
noncomputable section
namespace Diffraction.Continuum.Check
open Finset

theorem digit_last (r n : ℕ) : digit r n n = r%base := by simp [digit]

theorem digit_prev {i n : ℕ} (hi : i ≤ n) (r : ℕ) :
    digit r (n+1) i = digit (r/base) n i := by
  rw [digit,digit,Nat.div_div_eq_div_mul,show n+1-i = 1+(n-i) by omega,pow_add,pow_one]

theorem digit_constant {r n k : ℕ} (hc : constantRow k (n+1) r = true)
    {i : ℕ} (hi : i ≤ n) : digit r n i = k := by
  induction n generalizing r i with
  | zero =>
    obtain rfl : i = 0 := by omega
    simp [constantRow] at hc
    exact (digit_last _ _).trans hc
  | succ n ih =>
    rw [constantRow, Bool.and_eq_true,beq_iff_eq] at hc
    rcases eq_or_lt_of_le hi with he | he
    · rw [he,digit_last,hc.1]
    rw [digit_prev (show i ≤ n by omega)]
    exact ih hc.2 (by omega)

theorem rowCost_sum (t : Design) (j n r s : ℕ) :
    rowCost t j n r s =
      ∑ i ∈ range n, t.weight i j * faces (digit r n i) (digit r n (i+1))
        (digit s n i) (digit s n (i+1)) := by
  induction n generalizing r s with
  | zero => simp [rowCost]
  | succ n ih =>
    rw [rowCost,sum_range_succ,ih,add_comm]
    congr 1
    · apply sum_congr rfl
      intro i hi
      have hi' := mem_range.mp hi
      rw [digit_prev hi'.le,digit_prev hi',digit_prev hi'.le,digit_prev hi']
    · rw [digit_last,digit_last,digit_prev le_rfl,digit_prev le_rfl,digit_last,digit_last]

theorem Strip.interpret {t : Design} {a b r s c : ℕ} (hs : Strip t a b r s c) :
    a < b ∧ ∃ f : ℕ → ℕ, f a = r ∧ f b = s ∧
      (∀ j, a ≤ j → j ≤ b → boundary t j (f j) = true) ∧
      c = ∑ j ∈ Ico a b, rowCost t j t.cols (f j) (f (j+1)) := by
  induction hs with
  | @leaf j r s c h =>
    simp only [verifyRow,Bool.and_eq_true,beq_iff_eq] at h
    refine ⟨Nat.lt_succ_self _,fun i => if i = j then r else s,if_pos rfl,
      if_neg (by omega),?_,?_⟩
    · intro i hlo hhi
      rcases show i = j ∨ i = j+1 by omega with rfl | rfl
      · exact by simpa using h.1.1
      simpa using h.1.2
    · simpa [Nat.Ico_succ_singleton] using h.2.symm
  | @join a b c r s v x y _ _ hl hr =>
    obtain ⟨hab,f,fa,fb,bf,ef⟩ := hl
    obtain ⟨hbc,g,gb,gc,bg,eg⟩ := hr
    let q := fun i => if i < b then f i else g i
    have qf (i : ℕ) (hi : i ≤ b) : q i = f i := by
      rcases eq_or_lt_of_le hi with rfl | hi
      · simp [q,fb,gb]
      exact if_pos hi
    have qg (i : ℕ) (hi : b ≤ i) : q i = g i := if_neg (not_lt.mpr hi)
    refine ⟨hab.trans hbc,q,(qf a hab.le).trans fa,(qg c hbc.le).trans gc,?_,?_⟩
    · intro i hlo hhi
      rcases le_total i b with hi | hi
      · rw [qf i hi]
        exact bf i hlo hi
      rw [qg i hi]
      exact bg i hi hhi
    · rw [← sum_Ico_consecutive _ hab.le hbc.le,ef,eg]
      congr 1
      · apply sum_congr rfl
        intro i hi
        obtain ⟨_,hi⟩ := mem_Ico.mp hi
        rw [qf i hi.le,qf (i+1) hi]
      · apply sum_congr rfl
        intro i hi
        obtain ⟨hi,_⟩ := mem_Ico.mp hi
        rw [qg i hi,qg (i+1) (by omega)]

theorem square_cast (a b : ℕ) : (square a b : ℝ) = ((a:ℝ)-b)^2 := by
  rw [square,Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,Nat.cast_sub h]
    ring
  rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,Nat.cast_sub h]
  ring

theorem faces_cast (a b c d : ℕ) :
    (faces a b c d : ℝ) = edgeSquares (a:ℝ) b c d := by
  simp only [faces,edgeSquares,Nat.cast_add,square_cast]

def unpack (t : Design) (f : ℕ → ℕ) : Nodes :=
  fun i j => (digit (f j) t.cols i : ℝ) / scale

theorem scale_pos : (0:ℝ) < scale := by norm_num [scale]

theorem unpack_left_right {t : Design} {f : ℕ → ℕ}
    (hb : ∀ j ≤ t.rows, boundary t j (f j) = true) (hd : t.dual = false) :
    LeftRight t.cols t.rows (unpack t f) := by
  intro j hj
  have hx := hb j hj
  simp [boundary,hd] at hx
  simp [unpack,hx.1,digit_last,hx.2,scale_pos.ne']

theorem unpack_bottom_top {t : Design} {f : ℕ → ℕ}
    (hb : ∀ j ≤ t.rows, boundary t j (f j) = true) (hd : t.dual = true) :
    BottomTop t.cols t.rows (unpack t f) := by
  intro i hi
  have hx := hb 0 (Nat.zero_le _)
  have hy := hb t.rows le_rfl
  simp only [boundary, hd, if_true, Bool.and_eq_true, Bool.or_eq_true,bne_iff_ne] at hx hy
  have h0 := digit_constant (hx.1.resolve_left (not_not.mpr rfl)) hi
  have h1 := digit_constant (hy.2.resolve_left (not_not.mpr rfl)) hi
  simp [unpack,h0,h1,scale_pos.ne']

/-- The original material field. `mask` encodes its coarse support. -/
def medium (w mask den : ℕ) : Conductivity :=
  fun i j => if mask.testBit (j*w+i) then 1 else 1/(den:ℝ)

/-- The same material partitioned into `m` by `m` subcells per square. -/
def refined (m : ℕ) (σ : Conductivity) : Conductivity := fun i j => σ (i/m) (j/m)

def field (t : Design) : Conductivity :=
  let σ := refined t.mesh (medium t.width t.mask t.den)
  if t.dual then reciprocal σ else σ

def factor (t : Design) : ℝ := if t.dual then 1 else t.den

theorem weight_eq (t : Design) (hd : 0 < t.den) (i j : ℕ) :
    (t.weight i j : ℝ) / factor t = field t i j := by
  have hd' : (t.den : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  cases he : t.dual <;> cases ho : t.occupied (i/t.mesh) (j/t.mesh) <;>
    unfold Design.occupied at ho <;>
    simp [Design.weight,Design.occupied,field,refined,medium,reciprocal,factor,he,ho,hd']

theorem energy_exact (t : Design) (hd : 0 < t.den) (f : ℕ → ℕ) :
    energy t.cols t.rows (field t) (triangle (unpack t f)) =
      (↑(∑ j ∈ range t.rows, rowCost t j t.cols (f j) (f (j+1))) : ℝ) /
        (2 * (scale:ℝ)^2 * factor t) := by
  rw [energy,Nat.cast_sum,sum_div]
  apply sum_congr rfl
  intro j _
  rw [rowCost_sum,Nat.cast_sum,sum_div]
  apply sum_congr rfl
  intro i _
  rw [triangle_energy,← weight_eq t hd, Nat.cast_mul,faces_cast]
  unfold edgeSquares unpack
  ring

theorem Certified.interpret {t : Design} {c : ℕ} (h : Certified t c) (hd : 0 < t.den) :
    ∃ p : Nodes, (t.dual = false → LeftRight t.cols t.rows p) ∧
      (t.dual = true → BottomTop t.cols t.rows p) ∧
      energy t.cols t.rows (field t) (triangle p) = (c:ℝ) / (2 * (scale:ℝ)^2 * factor t) := by
  obtain ⟨r,s,ht⟩ := h
  obtain ⟨_,f,_,_,hb,hc⟩ := ht.interpret
  rw [Nat.Ico_zero_eq_range] at hc
  have hb' := fun j => hb j (Nat.zero_le j)
  exact ⟨unpack t f,unpack_left_right hb',unpack_bottom_top hb',
    by rw [energy_exact t hd,hc]⟩

theorem medium_pos {den : ℕ} (hd : 0 < den) (w mask i j : ℕ) : 0 < medium w mask den i j := by
  unfold medium
  split <;> positivity

def primalValue (den cost : ℕ) : ℝ := (cost:ℝ) / (2 * (scale:ℝ)^2 * den)
def dualValue (cost : ℕ) : ℝ := (cost:ℝ) / (2 * (scale:ℝ)^2)

variable {w h m a b den pA dA pB dB : ℕ}

/-- Four complete integer certificates produce a rigorous ratio interval.
Both materials are piecewise constant on the original coarse squares. -/
theorem checked_enclosure (hw : 0 < w) (hh : 0 < h) (hm : 0 < m) (hd : 0 < den)
    (ha : Certified ⟨w,h,m,a,den,false⟩ pA)
    (ha' : Certified ⟨w,h,m,a,den,true⟩ dA)
    (hb : Certified ⟨w,h,m,b,den,false⟩ pB)
    (hb' : Certified ⟨w,h,m,b,den,true⟩ dB) :
    let ratio := conductance (w*m) (h*m) (refined m (medium w a den)) /
      conductance (w*m) (h*m) (refined m (medium w b den))
    1 / (dualValue dA * primalValue den pB) ≤ ratio ∧ ratio ≤ primalValue den pA * dualValue dB := by
  obtain ⟨A,hA,_,eA⟩ := ha.interpret hd
  obtain ⟨A',_,hA',eA'⟩ := ha'.interpret hd
  obtain ⟨B,hB,_,eB⟩ := hb.interpret hd
  obtain ⟨B',_,hB',eB'⟩ := hb'.interpret hd
  have hE := enclosure (Nat.mul_pos hw hm) (Nat.mul_pos hh hm)
    (σA := refined m (medium w a den)) (σB := refined m (medium w b den))
    (fun _ _ => medium_pos hd _ _ _ _) (fun _ _ => medium_pos hd _ _ _ _)
    (hA rfl) (hA' rfl) (hB rfl) (hB' rfl)
  simp only [Design.cols, Design.rows, field, factor, Bool.false_eq_true, if_false,
    if_true,mul_one] at eA eA' eB eB'
  simpa only [primal, dual, eA,eA',eB,eB', primalValue, dualValue] using hE

end Diffraction.Continuum.Check
