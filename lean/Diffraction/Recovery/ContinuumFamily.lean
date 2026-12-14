import Diffraction.Recovery.ContinuumTrial

/-!
# Theorem 6. Conductance contrast of the Theorem 3 family

The conductivity fields below use the occupied cells of the same
polynomials as the diffraction and electrical proofs.
-/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Continuum
open Finset

open Classical in
/-- Conductivity one in a filled square, `ε` in an empty square. -/
def material (P : Barrier.Board) (ε : ℝ) : Conductivity :=
  fun i j => if P i j then 1 else ε

def conductanceA (r s : ℕ) (ε : ℝ) : ℝ :=
  conductance (7*s+5) (3*r) (material (Family.occupied (Family.A r s)) ε)

def conductanceB (r s : ℕ) (ε : ℝ) : ℝ :=
  conductance (7*s+5) (3*r) (material (Family.occupied (Family.B r s)) ε)

variable {r s w h : ℕ} {ε : ℝ} {P : Barrier.Board}

theorem material_nonneg (hε : 0 < ε) (i j : ℕ) : 0 ≤ material P ε i j := by
  unfold material
  split <;> positivity

theorem material_bounds (P : Barrier.Board) (hw : 0 < w) (hε : 0 < ε) (he : ε ≤ 1) :
    ε * h / w ≤ conductance w h (material P ε) ∧
      conductance w h (material P ε) ≤ (h : ℝ) / w := by
  apply sheet_bounds hw hε <;> intro i j <;> unfold material <;> split <;> linarith

private theorem count_weight {S : Finset ℕ} (hS : S ⊆ range w) (c : ℝ) :
    (∑ i ∈ range w, if i ∈ S then c else 0) = S.card * c := by
  rw [← sum_subset hS (f := fun i => if i ∈ S then c else 0)
    (by intro i _ hi; exact if_neg hi)]
  rw [sum_congr rfl (g := fun _ => c) (fun _ hi => if_pos hi), sum_const, nsmul_eq_mul]

/-- Restrict the energy to the full conducting band. -/
theorem conducting_band (r s : ℕ) (hε : 0 < ε) :
    (r : ℝ) / (7*s+5) ≤ conductanceA r s ε := by
  rw [conductanceA, Family.board_A]
  let S := Ico r (2*r)
  have hS : S ⊆ range (3*r) := by
    intro j hj
    obtain ⟨_,hj⟩ := mem_Ico.mp hj
    exact mem_range.mpr (by omega)
  have hn : S.card = r := by rw [Nat.card_Ico]; omega
  have hc : (∑ j ∈ range (3*r), if j ∈ S then (1:ℝ) else 0) = r := by
    rw [count_weight hS, hn, mul_one]
  have hw : 0 < 7*s+5 := by omega
  rw [← hc, ← Nat.cast_ofNat (R := ℝ) (n := 5), ← Nat.cast_ofNat (R := ℝ) (n := 7),
    ← Nat.cast_mul, ← Nat.cast_add]
  apply conductance_lower hw
  · intro j
    split <;> norm_num
  intro j hj i hi
  by_cases hj' : j ∈ S
  · obtain ⟨hj₁,hj₂⟩ := mem_Ico.mp hj'
    have ha : Repeater.live r s i j := .inr (.inl ⟨hj₁,hj₂,hi⟩)
    simp [material,ha,hj']
  · rw [if_neg hj']
    exact material_nonneg hε i j

def emptyColumns (s : ℕ) : Finset ℕ := (range s).image (fun i => 7*i+5)

theorem emptyColumns_card (s : ℕ) : (emptyColumns s).card = s := by
  rw [emptyColumns, card_image_of_injective, card_range]
  intro i j e
  change 7*i+5 = 7*j+5 at e
  omega

theorem emptyColumns_inside (s : ℕ) : emptyColumns s ⊆ range (7*s+5) := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  have := mem_range.mp hj
  exact mem_range.mpr (by omega)

theorem emptyColumns_dead {i : ℕ} (hi : i ∈ emptyColumns s) (r j : ℕ) :
    ¬ Repeater.dead r s i j := by
  obtain ⟨n,_,rfl⟩ := mem_image.mp hi
  unfold Repeater.dead
  omega

/-- Put all voltage increments in the `s` empty columns. -/
theorem insulating_columns (r : ℕ) (hs : 0 < s) (hε : 0 < ε) :
    conductanceB r s ε ≤ 3 * r * (ε / s) := by
  rw [conductanceB, Family.board_B]
  let d := fun i => if i ∈ emptyColumns s then 1/(s:ℝ) else 0
  have hs' : (s:ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  have hd : ∑ i ∈ range (7*s+5), d i = 1 := by
    rw [count_weight (emptyColumns_inside s), emptyColumns_card, mul_one_div, div_self hs']
  have hc (j : ℕ) : (∑ i ∈ range (7*s+5), material (Repeater.dead r s) ε i j * d i ^ 2)
      = ε / s := by
    calc
      _ = ∑ i ∈ range (7*s+5), if i ∈ emptyColumns s then ε * (1/(s:ℝ))^2 else 0 := by
        apply sum_congr rfl
        intro i _
        by_cases hi : i ∈ emptyColumns s
        · simp [d,material,hi,emptyColumns_dead hi r j]
        · simp [d,hi]
      _ = _ := by
        rw [count_weight (emptyColumns_inside s), emptyColumns_card]
        field_simp
  have hb := conductance_upper (h := 3*r) (R := ε/s) (by omega)
    (material_nonneg (P := Repeater.dead r s) hε) hd (fun j _ => (hc j).le)
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hb

/-- The continuum bound for every pair of positive defect budgets, with
no additional hypotheses on current density or an attained minimum. -/
theorem theorem6 (hr : 0 < r) (hs : 0 < s) (hε : 0 < ε) (he : ε ≤ 1) :
    (s:ℝ) / (3*(7*s+5)*ε) ≤ conductanceA r s ε / conductanceB r s ε ∧
      conductanceA r s ε / conductanceB r s ε ≤ 1 / ε := by
  have hw : 0 < 7*s+5 := by omega
  have ha : conductanceA r s ε ≤ 3 * (r:ℝ) / (7*s+5) := by
    simpa only [conductanceA,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] using
      (material_bounds (h := 3*r) (Family.occupied (Family.A r s)) hw hε he).2
  have hb : ε * (3*(r:ℝ)) / (7*s+5) ≤ conductanceB r s ε := by
    simpa only [conductanceB,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] using
      (material_bounds (h := 3*r) (Family.occupied (Family.B r s)) hw hε he).1
  have hbpos : 0 < conductanceB r s ε := lt_of_lt_of_le (by positivity) hb
  constructor
  · calc
      _ = ((r:ℝ) / (7*s+5)) / (3 * r * (ε/s)) := by field_simp
      _ ≤ ((r:ℝ) / (7*s+5)) / conductanceB r s ε :=
        div_le_div_of_nonneg_left (by positivity) hbpos (insulating_columns r hs hε)
      _ ≤ _ := div_le_div_of_nonneg_right (conducting_band r s hε) hbpos.le
  · calc
      _ ≤ (3*(r:ℝ) / (7*s+5)) / conductanceB r s ε :=
        div_le_div_of_nonneg_right ha hbpos.le
      _ ≤ (3*(r:ℝ) / (7*s+5)) / (ε * (3*r) / (7*s+5)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hb
      _ = _ := by field_simp

theorem example_lower_bound :
    (38461.53 : ℝ) ≤ conductanceA 3 3 (1/10^6) / conductanceB 3 3 (1/10^6) := by
  apply le_trans _ (theorem6 (r := 3) (s := 3) (ε := 1/10^6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  norm_num

end Diffraction.Continuum
