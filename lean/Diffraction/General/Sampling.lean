import Diffraction.General.Theorem11

set_option autoImplicit false
noncomputable section
namespace Diffraction.General
open AddMonoidAlgebra Finset
open scoped Pointwise


/-! Uniform sampling from the endpoint-constrained strings.
The fraction of pairs violating a sufficient condition is bounded directly
by counting the two failure sets. -/

open Classical in
def draws (n : ℕ) (b : Bool) := (univ : Finset (Word n)).filter (fun d => Ends d b)

theorem draws_card (n : ℕ) (b : Bool) : 2^(n-2) ≤ (draws n b).card := by
  classical
  unfold draws
  obtain ⟨D,hd,good⟩ := end_words n b
  exact hd.trans (card_le_card fun w hw => mem_filter.mpr ⟨mem_univ _,good w hw⟩)

theorem failure_ratio {k a b : ℕ} (hk : 0 < k) (split : a+b = 1024*k)
    {F D : ℕ} (hf : F ≤ 2^a) (hd : 2^(1024*k-2) ≤ D) :
    (F:ℝ) / D ≤ 4 / 2^b := by
  have hd' : (0:ℝ) < D := by exact_mod_cast lt_of_lt_of_le (by positivity) hd
  rw [div_le_div_iff₀ hd' (by positivity)]
  have hn : F * 2^b ≤ 4*D := calc
    _ ≤ 2^a * 2^b := Nat.mul_le_mul_right _ hf
    _ = 4 * 2^(1024*k-2) := by
      rw [← pow_add,split,show 4 = (2:ℕ)^2 by decide,← pow_add]
      congr 1
      omega
    _ ≤ _ := Nat.mul_le_mul_left _ hd
  exact_mod_cast hn

open Classical in
def failedPairs (k : ℕ) :=
  (draws (1024*k) false ×ˢ draws (1024*k) true).filter
    (fun p => ¬ (HGood k p.1 ∧ VGood k p.2))

/-- Page 24. Draw each free bit independently and fairly. The denominator
is the number of all admissible pairs. A pair that violates a sufficient
condition may still be a valid design. -/
theorem sampling (k : ℕ) (hk : 0 < k) :
    ((failedPairs k).card:ℝ) / (draws (1024*k) false ×ˢ draws (1024*k) true).card ≤
      4 / 2^(187*k) + 4 / 2^(92*k) := by
  classical
  let D := draws (1024*k) false
  let S := draws (1024*k) true
  let F := D.filter (fun d => ¬ HGood k d)
  let G := S.filter (fun s => ¬ VGood k s)
  have badD := horizontal_failure k hk F (fun _ h => (mem_filter.mp h).2)
  have badS := vertical_failure k hk G (fun _ h => (mem_filter.mp h).2)
  have inc : failedPairs k ⊆ (F ×ˢ S) ∪ (D ×ˢ G) := by
    intro p hp
    obtain ⟨hm,hb⟩ := mem_filter.mp hp
    obtain ⟨hd,hs⟩ := mem_product.mp hm
    by_cases h : HGood k p.1
    · exact mem_union.mpr (.inr (mem_product.mpr ⟨hd,
        mem_filter.mpr ⟨hs, fun z => hb ⟨h,z⟩⟩⟩))
    exact mem_union.mpr (.inl (mem_product.mpr ⟨mem_filter.mpr ⟨hd,h⟩,hs⟩))
  have up := (card_le_card inc).trans (card_union_le _ _)
  rw [card_product,card_product] at up
  have hd : 2^(1024*k-2) ≤ D.card := draws_card _ _
  have hs : 2^(1024*k-2) ≤ S.card := draws_card _ _
  have pd : (0:ℝ) < D.card := by exact_mod_cast lt_of_lt_of_le (by positivity) hd
  have ps : (0:ℝ) < S.card := by exact_mod_cast lt_of_lt_of_le (by positivity) hs
  rw [card_product,Nat.cast_mul]
  calc
    _ ≤ ((F.card:ℝ)*S.card + (D.card:ℝ)*G.card) / ((D.card:ℝ)*S.card) :=
      div_le_div_of_nonneg_right (by exact_mod_cast up) (by positivity)
    _ = (F.card:ℝ)/D.card + (G.card:ℝ)/S.card := by
      rw [add_div, mul_div_mul_right _ _ ps.ne',mul_div_mul_left _ _ pd.ne']
    _ ≤ _ := add_le_add (failure_ratio hk (by omega) badD hd)
      (failure_ratio hk (by omega) badS hs)

end Diffraction.General
