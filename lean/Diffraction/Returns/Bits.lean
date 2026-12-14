import Diffraction.Returns.Count

set_option autoImplicit false
noncomputable section
namespace Diffraction.Returns
open General AddMonoidAlgebra Finset
open scoped Pointwise


/-! Binary encoding of any Figure 1 support as an integer. Both half-words
are sparse. Different sites never contribute to the same bit. -/

abbrev Pattern := Finset ℕ
def Legal (S : Pattern) : Prop := ∀ i ∈ S, i < 54
def low (i : ℕ) := 6 * lagIndex i
def high (i : ℕ) := 6 * (187 - lagIndex i)
def places (S : Pattern) := S.image low ∪ S.image high
def ink (S : Pattern) := ∑ t ∈ places S, 2^t
def change (S T : Pattern) := (S \ T) ∪ (T \ S)

variable {S T : Pattern}

theorem lag_bound {i : ℕ} (hi : i < 54) : lagIndex i ≤ 93 := by
  unfold lagIndex; omega

theorem lag_inj {i j : ℕ} (e : lagIndex i = lagIndex j) : i = j := by
  unfold lagIndex at e; omega

theorem low_inj : Function.Injective low := by
  intro i j e
  exact lag_inj (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 6) e)

theorem high_inj (hs : Legal S) : Set.InjOn high ↑S := by
  intro i hi j hj e
  have := lag_bound (hs i hi)
  have := lag_bound (hs j hj)
  unfold high at e
  exact lag_inj (by omega)

theorem separate (hs : Legal S) (ht : Legal T) : Disjoint (S.image low) (T.image high) := by
  apply disjoint_left.mpr
  intro t hm hn
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
  obtain ⟨j,hj,e⟩ := mem_image.mp hn
  have := lag_bound (hs i hi)
  have := lag_bound (ht j hj)
  unfold high low at e
  omega

theorem sum_bits_lt (n : ℕ) (bound : ∀ t ∈ S, t < n) : ∑ t ∈ S, 2^t < 2^n := by
  have geom (k : ℕ) : (∑ t ∈ range k, 2^t) + 1 = 2^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ,pow_succ];omega
  have inc : S ⊆ range n := fun t h => mem_range.mpr (bound t h)
  exact lt_of_le_of_lt (sum_le_sum_of_subset inc) (by have := geom n;omega)

theorem test_bit_sum (S : Pattern) (j : ℕ) :
    (∑ t ∈ S, 2^t : ℕ).testBit j = true ↔ j ∈ S := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert k S b ih =>
    rw [sum_insert (fun e => (lt_irrefl k) (b _ e)),add_comm,
      ← Nat.or_two_pow_eq_add_of_lt (sum_bits_lt k b), Nat.testBit_or,
      Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih,mem_insert]
    exact or_comm.trans (by rw [eq_comm])

theorem bit_ink (S : Pattern) (j : ℕ) :
    (ink S).testBit j = true ↔ ∃ i ∈ S, low i = j ∨ high i = j := by
  rw [ink,test_bit_sum,places,mem_union,mem_image,mem_image]
  aesop

theorem change_mem (i : ℕ) : i ∈ change S T ↔ (i ∈ S ∧ i ∉ T) ∨ (i ∈ T ∧ i ∉ S) := by
  simp [change]

theorem Legal.change_ok (hs : Legal S) (ht : Legal T) : Legal (change S T) := by
  intro i hi
  rcases change_mem i |>.mp hi with h|h
  · exact hs i h.1
  exact ht i h.1

theorem hit_unique {i l j : ℕ} (hi : i < 54) (hl : l < 54)
    (h : low i = j ∨ high i = j) (g : low l = j ∨ high l = j) : i = l := by
  have := lag_bound hi
  have := lag_bound hl
  unfold low high at h g
  exact lag_inj (by omega)

theorem changed_bits (hs : Legal S) (ht : Legal T) :
    ink (change S T) = ink S ^^^ ink T := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor]
  apply Bool.eq_iff_iff.mpr
  have aux {U V : Pattern} (hu : Legal U) (hv : Legal V) (i : ℕ)
      (hi : i ∈ U) (h : low i = j ∨ high i = j) :
      (ink V).testBit j = true ↔ i ∈ V := by
    rw [bit_ink]
    refine ⟨?_,fun m => ⟨i,m,h⟩⟩
    rintro ⟨l,hl,g⟩
    rwa [hit_unique (hu _ hi) (hv _ hl) h g]
  rw [bit_ink]
  constructor
  · rintro ⟨i,hi,h⟩
    rcases (change_mem i).mp hi with g|g
    · have a := (bit_ink S j).mpr ⟨i,g.1,h⟩
      have b := mt (aux hs ht i g.1 h).mp g.2
      simp_all
    · have a := (bit_ink T j).mpr ⟨i,g.1,h⟩
      have b := mt (aux ht hs i g.1 h).mp g.2
      simp_all
  · cases a : (ink S).testBit j <;> cases b : (ink T).testBit j <;> simp
    · obtain ⟨i,hi,h⟩ := (bit_ink T j).mp b
      exact ⟨i,(change_mem i).mpr (.inr ⟨hi,mt (aux ht hs i hi h).mpr (by simp [a])⟩),h⟩
    · obtain ⟨i,hi,h⟩ := (bit_ink S j).mp a
      exact ⟨i,(change_mem i).mpr (.inl ⟨hi,mt (aux hs ht i hi h).mpr (by simp [b])⟩),h⟩

end Diffraction.Returns
