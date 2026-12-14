import Diffraction.Family.Parity

/-! Local column counts for Theorem 5. Inclusion-exclusion gives the number
of empty columns. The middle and outer-pair counts are correlation bins. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Family.Three
open General Finset
variable {w g : ℕ} {p q : XY}

def adjacent (w : ℕ) (p : XY) : ℤ := ∑ x ∈ range w,
  atXY p x 1 * (atXY p x 0 + atXY p x 2)

def overlap (w : ℕ) (p : XY) : ℤ := ∑ x ∈ range w, atXY p x 0 * atXY p x 2

def filled (w : ℕ) (p : XY) : ℤ := ∑ x ∈ range w,
  atXY p x 0 * atXY p x 1 * atXY p x 2

private theorem above (hp : InBox w 3 p) (x y : ℤ) (hy : 3 ≤ y) : atXY p x y = 0 := by
  by_contra h
  have := hp x y h
  omega

theorem adjacent_bin (hp : InBox w 3 p) : adjacent w p = atXY (corr p) 0 (-1) := by
  have e := corr_rect hp 0 1
  simp only [neg_zero,add_zero] at e
  rw [e,adjacent]
  refine sum_congr rfl (fun x _ => ?_)
  norm_num [sum_range_succ,above hp x 3 (by decide)]
  ring

theorem overlap_bin (hp : InBox w 3 p) : overlap w p = atXY (corr p) 0 (-2) := by
  have e := corr_rect hp 0 2
  simp only [neg_zero,add_zero] at e
  rw [e,overlap]
  refine sum_congr rfl (fun x _ => ?_)
  norm_num [sum_range_succ,above hp x 3 (by decide),above hp x 4 (by decide)]

private theorem odd_identity (hp : InBox w 3 p) (bp : Binary p) :
    oddCount p = pop w p 0 + pop w p 1 + pop w p 2 -
      2*(adjacent w p + overlap w p) + 4*filled w p := by
  rw [odd_sum hp]
  simp only [pop,adjacent,overlap,filled,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,
    mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  rw [column_eq hp]
  exact odd_triple (bp i 0) (bp i 1) (bp i 2)

private theorem empty_identity (bp : Binary p) (w : ℕ) :
    ((emptyColumns w p).card:ℤ) = w - (pop w p 0 + pop w p 1 + pop w p 2) +
      (adjacent w p + overlap w p) - filled w p := by
  have size : (w:ℤ) = ∑ _ ∈ range w, (1:ℤ) := by simp
  rw [emptyColumns,← sum_boole,size]
  simp only [pop,adjacent,overlap,filled,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat,
    ← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  rcases bp i 0 with h₀ | h₀ <;> rcases bp i 1 with h₁ | h₁ <;>
    rcases bp i 2 with h₂ | h₂ <;> norm_num [h₀,h₁,h₂]

private theorem filled_nonneg (bp : Binary p) (w : ℕ) : 0 ≤ filled w p := by
  apply sum_nonneg
  intro i _
  rcases bp i 0 with h₀ | h₀ <;> rcases bp i 1 with h₁ | h₁ <;>
    rcases bp i 2 with h₂ | h₂ <;> norm_num [h₀,h₁,h₂]

private theorem overlap_le (bp : Binary p) (w : ℕ) :
    overlap w p ≤ pop w p 0 ∧ overlap w p ≤ pop w p 2 := by
  simp only [overlap,pop,Nat.cast_zero,Nat.cast_ofNat]
  constructor <;> apply sum_le_sum <;> intro i _ <;>
    rcases bp i 0 with h₀ | h₀ <;> rcases bp i 2 with h₂ | h₂ <;> norm_num [h₀,h₂]

/-- This expression counts columns consisting of exactly one outer site. -/
private theorem singletons_nonneg (bp : Binary p) (w : ℕ) :
    0 ≤ pop w p 0 + pop w p 2 - adjacent w p - 2*(overlap w p - filled w p) := by
  simp only [pop,adjacent,overlap,filled,Nat.cast_zero,Nat.cast_ofNat,mul_sum,
    ← sum_add_distrib,← sum_sub_distrib]
  apply sum_nonneg
  intro i _
  rcases bp i 0 with h₀ | h₀ <;> rcases bp i 1 with h₁ | h₁ <;>
    rcases bp i 2 with h₂ | h₂ <;> norm_num [h₀,h₁,h₂]

private theorem mid_full (bp : Binary p) (hm : pop w p 1 = w) :
    adjacent w p = pop w p 0 + pop w p 2 ∧ filled w p = overlap w p := by
  have full (i : ℕ) (hi : i ∈ range w) : atXY p i 1 = 1 := by
    simpa using (pop_full bp w 1).mp hm i (mem_range.mp hi)
  simp only [adjacent,pop,filled,overlap,Nat.cast_zero,Nat.cast_ofNat,← sum_add_distrib]
  constructor <;> apply sum_congr rfl <;> intro i hi <;> rw [full i hi] <;> ring

/-- With k full columns in the second mask, its outer rows overlap
in g+k columns. The two odd-column counts differ by exactly 4g. -/
theorem column_counts (a : Admissible w g p q) (hg : 0 < g) :
    ∃ l k : ℤ, 0 ≤ l ∧ 0 ≤ k ∧ pop w p 0 + pop w p 2 = w - 2*(g:ℤ) - l ∧
      (g:ℤ)+k ≤ pop w q 0 ∧ (g:ℤ)+k ≤ pop w q 2 ∧
      oddCount p = 4*(g:ℤ)+l+2*k ∧ oddCount q = l+2*k ∧ 2 ≤ l+2*k := by
  obtain ⟨mid,other,outer,_⟩ := projected a hg
  obtain ⟨adj,all⟩ := mid_full a.binaryA mid
  have same₁ : adjacent w p = adjacent w q := by
    rw [adjacent_bin a.boxA,adjacent_bin a.boxB,a.homometric]
  have same₂ : overlap w p = overlap w q := by
    rw [overlap_bin a.boxA,overlap_bin a.boxB,a.homometric]
  have he := empty_identity a.binaryB w
  rw [a.empty] at he
  have ho := odd_identity a.boxA a.binaryA
  have ho' := odd_identity a.boxB a.binaryB
  have h₀ := filled_nonneg a.binaryB w
  have h₁ := singletons_nonneg a.binaryB w
  have h₂ := overlap_le a.binaryB w
  have hp : 2 ≤ oddCount p := by omega
  have hq := parity_obstruction a.homometric hp
  exact ⟨w-2*(g:ℤ)-pop w q 1,filled w q,by omega,h₀,by omega,by omega,
    by omega,by omega,by omega,by omega⟩

/-- Squared lower bound, including the sign needed to take square roots. -/
theorem width_squared (a : Admissible w g p q) (hg : 0 < g) :
    0 ≤ (w:ℤ)-4*g-2 ∧ 8*(g:ℤ)*(g+1) ≤ ((w:ℤ)-4*g-2)^2 := by
  obtain ⟨_,_,outer,product⟩ := projected a hg
  obtain ⟨l,k,hl,hk,row,top,bottom,_,_,parity⟩ := column_counts a hg
  have hp := add_nonneg (pop_nonneg a.binaryA w 0) (pop_nonneg a.binaryA w 2)
  rcases le_total (pop w q 0) (pop w q 2) with ht | hb
  · apply Counts.lower (by omega) hp (show 2*pop w q 0 ≤ w by omega) _ row hl hk top parity
    rw [product,show (w:ℤ)-pop w q 0 = pop w q 2 by omega,mul_comm]
  · apply Counts.lower (by omega) hp (show 2*pop w q 2 ≤ w by omega) _ row hl hk bottom parity
    rw [product,show (w:ℤ)-pop w q 2 = pop w q 0 by omega]

end Diffraction.Family.Three
