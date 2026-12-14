import Diffraction.Returns.Projection

set_option autoImplicit false
noncomputable section
namespace Diffraction.Returns
open General AddMonoidAlgebra Finset
open scoped Pointwise


/-! Carry-free products in radix 64. We prove the converse for the
**unreduced** integer product. This validates the positive equalities
independently of the filter used for the negative test. -/
variable {S T : Pattern}

def bin (i j : ℕ) := lagIndex i + (93 - lagIndex j)
def hist (S : Pattern) (t : ℕ) : ℕ :=
  ∑ i ∈ S, ∑ j ∈ S, if bin i j = t then 1 else 0
def full (S : Pattern) := forward S * backward S

theorem bin_lt (hs : Legal S) {i : ℕ} (hi : i ∈ S) (j : ℕ) : bin i j < 187 := by
  have := lag_bound (hs i hi)
  unfold bin
  omega

theorem small_hist (hs : Legal S) (t : ℕ) : hist S t < 64 := by
  have size : S.card ≤ 54 :=
    (card_le_card (show S ⊆ range 54 from fun _ hi => mem_range.mpr (hs _ hi))).trans
      (le_of_eq (card_range _))
  have one (i : ℕ) : (∑ j ∈ S, if bin i j = t then 1 else 0 : ℕ) ≤ 1 := by
    rw [← sum_filter, sum_const, smul_eq_mul,mul_one,card_le_one]
    intro x hx y hy
    obtain ⟨xt,e⟩ := mem_filter.mp hx
    obtain ⟨yt,f⟩ := mem_filter.mp hy
    have := lag_bound (hs x xt)
    have := lag_bound (hs y yt)
    unfold bin at e f
    exact lag_inj (by omega)
  calc
    _ ≤ ∑ _i ∈ S, 1 := sum_le_sum fun i _ => one i
    _ < 64 := by simp;omega

theorem group_lags {A : Type*} [AddCommMonoid A] (hs : Legal S) (f : ℕ → A) :
    ∑ t ∈ range 187, hist S t • f t = ∑ i ∈ S, ∑ j ∈ S, f (bin i j) := by
  simp only [hist,sum_smul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp [ite_smul,bin_lt hs hi j]

def num (S : Pattern) (n : ℕ) := ∑ t ∈ range n, hist S t * 64^t

theorem full_num (hs : Legal S) : full S = num S 187 := by
  have e := group_lags hs (fun t => (64:ℕ)^t)
  simp only [smul_eq_mul] at e
  rw [num,e,full,forward,backward,Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [show 64 = (2:ℕ)^6 by decide,← pow_add,← pow_mul]
  simp only [low,bin,mul_add]

theorem num_lt (hs : Legal S) (n : ℕ) : num S n < 64^n := by
  induction n with
  | zero => simp [num]
  | succ n ih =>
    have digit := Nat.mul_le_mul_right (64^n) (show hist S n ≤ 63 from Nat.le_of_lt_succ (small_hist hs n))
    rw [num,sum_range_succ,pow_succ]
    unfold num at ih
    omega

theorem num_inj (hs : Legal S) (ht : Legal T) (n : ℕ) (e : num S n = num T n) :
    ∀ i < n, hist S i = hist T i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have s := num_lt hs n
    have t := num_lt ht n
    have step (U : Pattern) : num U (n+1) = num U n + 64^n * hist U n := by
      rw [num,num,sum_range_succ,mul_comm (hist U n)]
    rw [step,step] at e
    have l := congrArg (· % 64^n) e
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt s,Nat.mod_eq_of_lt t] at l
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|h
    · rw [l] at e
      exact Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_left_cancel e)
    exact ih l _ h


def atBin (t : ℕ) := dot (((t%11:ℕ):ℤ) - 5) (((t/11:ℕ):ℤ) - 8) 1

theorem at_bin {i j : ℕ} (hj : j < 54) : atBin (bin i j) =
    dot (((i%6:ℕ):ℤ)-((j%6:ℕ):ℤ)) (((i/6:ℕ):ℤ)-((j/6:ℕ):ℤ)) 1 := by
  have := lag_bound hj
  unfold atBin bin
  unfold lagIndex at *
  congr 1 <;> omega

theorem corr_bins (hs : Legal S) :
    corr (sheet S) = ∑ t ∈ range 187, hist S t • atBin t := by
  rw [group_lags hs,corr,sheet,map_sum,Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [dot_turn,dot_mul,at_bin (hs _ hj),mul_one,sub_eq_add_neg,sub_eq_add_neg]

theorem corr_of_full (hs : Legal S) (ht : Legal T) (e : full S = full T) :
    corr (sheet S) = corr (sheet T) := by
  rw [corr_bins hs,corr_bins ht]
  rw [full_num hs,full_num ht] at e
  refine sum_congr rfl fun i hi => ?_
  rw [num_inj hs ht 187 e _ (mem_range.mp hi)]

theorem full_iff (hs : Legal S) (ht : Legal T) :
    (∀ u v, intensity (sheet S) u v = intensity (sheet T) u v) ↔ full S = full T := by
  rw [intensity_eq_iff]
  refine ⟨fun e => ?_,corr_of_full hs ht⟩
  have eq := eval_corr hs
  rw [e,eval_corr ht] at eq
  unfold full
  exact_mod_cast eq.symm

end Diffraction.Returns
