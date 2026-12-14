import Diffraction.General.Theorem11
import Diffraction.Family.Area

set_option autoImplicit false
noncomputable section
namespace Diffraction.General
open AddMonoidAlgebra Finset
open scoped Pointwise


/-! # Necessary area and a universal upper bound on the separation

The zero-lag sign of a legitimate toggle even gives squared
separation at most four times the population plus one. -/
open scoped Real

variable {k w h : ℕ} {p : XY}

theorem area_necessary {pair : Bool → XY} (hw : 0 < w) (cert : Design w h k pair) :
    4 * (k+1)^2 ≤ w*h := by
  have l := Family.area_lower hw (Nat.succ_pos k) (Nat.succ_pos k) (cert.box false)
    (cert.box true) (cert.binary false) (cert.binary true)
    (intensity_eq_iff.mp cert.diffraction)
  rw [sq,← mul_assoc]
  apply (fun a b => (l a b).1)
  · intro E he hc
    have good := cert.wire E (possible_iff.mpr ⟨he,Nat.le_of_lt_succ hc⟩)
    rwa [edited_occupied (cert.binary _)] at good
  · intro E he hc
    have good := cert.gap E (possible_iff.mpr ⟨he,Nat.le_of_lt_succ hc⟩)
    rw [edited_occupied (cert.binary _)] at good
    exact fun hb => good (Family.diag_of_crosses hb)

theorem binary_energy_le (hp : Binary p) (hb : InBox w h p) :
    energy p ≤ (w:ℤ)*h := by
  have width : Columns p ⊆ (range w).image (fun x : ℕ => (x:ℤ)) := by
    intro i hi
    obtain ⟨j,hj⟩ := extract_column hi
    have := hb i j hj
    exact mem_image.mpr ⟨i.toNat,mem_range.mpr (by omega),by omega⟩
  have cardW : (Columns p).card ≤ w :=
    (card_le_card width).trans (card_image_le.trans (le_of_eq (card_range _)))
  have col (i : ℤ) : ∑ j ∈ (p.coeff i).coeff.support, atXY p i j ^ 2 ≤ (h:ℤ) := by
    have height : (p.coeff i).coeff.support ⊆ (range h).image (fun y : ℕ => (y:ℤ)) := by
      intro j hj
      have := hb i j (Finsupp.mem_support_iff.mp hj)
      exact mem_image.mpr ⟨j.toNat,mem_range.mpr (by omega),by omega⟩
    have cardH : (p.coeff i).coeff.support.card ≤ h :=
      (card_le_card height).trans (card_image_le.trans (le_of_eq (card_range _)))
    calc
      _ ≤ ∑ _j ∈ (p.coeff i).coeff.support, (1:ℤ) :=
        sum_le_sum fun j _ => by rcases hp i j with e|e <;> simp [e]
      _ ≤ _ := by simpa using (Int.ofNat_le.mpr cardH)
  calc
    _ ≤ ∑ _i ∈ Columns p, (h:ℤ) := sum_le_sum fun i _ => col i
    _ ≤ _ := by rw [sum_const,nsmul_eq_mul];gcongr

theorem energy_reflected (F : XY) :
    energy (F + turn F + 1) + energy (F - turn F) =
      4*energy F + 4*atXY F 0 0 + 1 := by
  have e : corr (F+turn F+1) + corr (F-turn F) =
      (corr F + corr F) + (corr F + corr F) + (F+turn F) + (F+turn F) + dot 0 0 1 := by
    simp only [corr,map_add,map_sub,map_one,turn_turn,dot_zero]
    ring
  rw [← corr_origin,← corr_origin,← corr_origin,← atXY_add,e]
  have one : atXY 1 0 0 = 1 := by
    rw [← dot_zero]
    simp only [dot_at, and_self, ↓reduceIte]
  simp only [atXY_add,atXY_turn,neg_zero,dot_zero,one]
  ring

theorem one_change_bound (hp : Binary p) (a : ℕ × ℕ) :
    energy (corr (editedMask p {a}) - corr p) ≤ 4*energy p + 1 := by
  let X := dot (a.1:ℤ) a.2 (editSign p a)
  let F := p * turn X
  have mono : corr X = 1 := by
    simp only [X,corr,dot_turn,dot_mul,add_neg_cancel]
    unfold editSign;split <;> norm_num
  have sign : atXY F 0 0 ≤ 0 := by
    simp only [F,X,dot_turn]
    simp only [atXY,dot,coeff_mul_single_apply,neg_neg,zero_add]
    change atXY p a.1 a.2 * editSign p a ≤ 0
    rcases hp a.1 a.2 with e|e <;> simp [editSign,e]
  have normF : energy F = energy p := by
    rw [← corr_origin,← corr_origin]
    simp [F,corr_mul,corr_turn,mono]
  have expand : corr (editedMask p {a}) - corr p = F + turn F + 1 := by
    have eq : editedMask p {a} = p+X := by simp [editedMask,delta,X]
    rw [eq,← mono]
    simp only [corr,F,map_add,map_mul,turn_turn]
    ring
  rw [expand]
  have h := energy_reflected F
  rw [normF] at h
  have low : 0 ≤ energy (F-turn F) := le_trans (Int.natCast_nonneg _) (mass_le_energy _)
  omega


/-- Every allowed one-site change gives an upper bound on the possible
minimum distance. The refined bound 4*area+1 is for squared RMS. -/
theorem one_change_rms (hw : 1 ≤ w) (hh : 1 ≤ h) (hp : Binary p) (hb : InBox w h p)
    (a : ℕ × ℕ) (ha : a.1 < w ∧ a.2 < h) :
    rms (gridIntensity w h (editedMask p {a})) (gridIntensity w h p) ^ 2 ≤ 4*(w:ℝ)*h+1 ∧
    rms (gridIntensity w h (editedMask p {a})) (gridIntensity w h p) ≤ 2*√((w:ℝ)*h)+1 := by
  have hi : inside w h {a} := by simpa [inside] using ha
  have h1 := one_change_bound hp a
  have h2 : energy (corr (editedMask p {a}) - corr p) ≤ 4*(w:ℤ)*h+1 := by
    linarith [binary_energy_le hp hb]
  have h3 : rms (gridIntensity w h (editedMask p {a})) (gridIntensity w h p)^2 ≤
      4*(w:ℝ)*h+1 := by
    rw [rms_sq,grid_parseval hw hh (edited_box hb hi) hb]
    exact_mod_cast h2
  refine ⟨h3,?_⟩
  nlinarith [Real.sqrt_nonneg ((w:ℝ)*h), Real.sq_sqrt (show 0 ≤ (w:ℝ)*h by positivity)]

end Diffraction.General
