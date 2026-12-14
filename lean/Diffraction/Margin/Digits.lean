import Diffraction.Margin.Survey

set_option autoImplicit false
noncomputable section
namespace Diffraction.Margin
open Returns General AddMonoidAlgebra Finset
open scoped Pointwise


/-! Reading the bits of an exact displacement histogram. Every digit
is below 64. The selected groups use only the first 93 digits and
the central population digit, which has index 93. -/

variable {S T : Pattern} {k i : ℕ}

theorem radix (n : ℕ) : 64^n = 2^(6*n) := by rw [pow_mul];rfl

theorem bit_num (hs : Legal S) (n j : ℕ) (h : j < 6*n) :
    (num S n).testBit j = (hist S (j/6)).testBit (j%6) := by
  induction n with
  | zero => omega
  | succ n ih =>
    have step : num S (n+1) = 2^(6*n) * hist S n + num S n := by
      rw [num,num,sum_range_succ,radix,mul_comm,add_comm]
    rw [step,Nat.testBit_two_pow_mul_add _ (by rw [← radix];exact num_lt hs n)]
    split
    · exact ih (by omega)
    rw [show j/6=n by omega,show j%6=j-6*n by omega]

theorem bit_full (hs : Legal S) {t r : ℕ} (ht : t < 187) (hr : r < 6) :
    (full S).testBit (6*t+r) = (hist S t).testBit r := by
  rw [full_num hs,bit_num hs _ _ (by omega),show (6*t+r)/6=t by omega,
    show (6*t+r)%6=r by omega]

theorem join_lt (k i n : ℕ) : joinDigits k i n < 2^(6*n) := by
  induction n with
  | zero => simp [joinDigits]
  | succ n ih =>
    rw [joinDigits,show 6*(n+1)=6*n+6 by omega,pow_add]
    simp only [Nat.shiftLeft_eq]
    split <;> omega

theorem bit_join {n j : ℕ} (h : (joinDigits k i n).testBit j = true) :
    j < 6*n ∧ j/6%k = i := by
  induction n with
  | zero => simp [joinDigits] at h
  | succ n ih =>
    rw [joinDigits] at h
    split at h
    next e =>
      rw [Nat.shiftLeft_eq,mul_comm,add_comm,Nat.testBit_two_pow_mul_add _ (join_lt k i n)] at h
      split at h
      · exact ⟨by omega,(ih h).2⟩
      have le : j-6*n < 6 := by
        by_contra! g
        have t : 63 < 2^(j-6*n) :=
          lt_of_lt_of_le (by decide : (63:ℕ) < 2^6) (Nat.pow_le_pow_right (by decide) g)
        simp [Nat.testBit_lt_two_pow t] at h
      rw [show j/6=n by omega]
      exact ⟨by omega,e⟩
    · rw [add_zero] at h
      have := ih h
      exact ⟨by omega,this.2⟩

set_option maxRecDepth 8192 in
set_option exponentiation.threshold 1024 in
theorem bit_view {j : ℕ} (h : (view k i).testBit j = true) :
    j < 564 ∧ (j/6=93 ∨ (j/6 < 93 ∧ j/6%k = i)) := by
  rw [view] at h
  split at h
  · simp at h
  rw [Nat.shiftLeft_eq,mul_comm,add_comm,Nat.testBit_two_pow_mul_add _ (join_lt k i 93)] at h
  split at h
  · exact ⟨by omega,.inr ⟨by omega,(bit_join h).2⟩⟩
  have le : j-558 < 6 := by
    by_contra! g
    have t : 63 < 2^(j-558) :=
      lt_of_lt_of_le (by decide : (63:ℕ) < 2^6) (Nat.pow_le_pow_right (by decide) g)
    simp [Nat.testBit_lt_two_pow t] at h
  exact ⟨by omega,.inl (by omega)⟩

theorem same_view (hs : Legal S) (ht : Legal T) (mid : hist S 93 = hist T 93)
    (agree : ∀ j < 93, j%k=i → hist S j = hist T j) :
    full S &&& view k i = full T &&& view k i := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and,Nat.testBit_and]
  cases h : (view k i).testBit j with
  | false => simp
  | true =>
    obtain ⟨b,e⟩ := bit_view h
    have g : hist S (j/6) = hist T (j/6) :=
      e.elim (fun f => by rw [f,mid]) (fun f => agree _ f.1 f.2)
    rw [full_num hs,full_num ht,bit_num hs _ _ (by omega),bit_num ht _ _ (by omega),g]

end Diffraction.Margin
