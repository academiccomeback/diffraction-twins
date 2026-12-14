import Diffraction.General.Words

/-! A fixed equation in a word and its reversal has few solutions.
Work directly with Laurent exponents in ℤ so neither clearing denominators
nor shifting the two progressions to a common origin is needed. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.General
open Finset AddMonoidAlgebra

namespace WordEquation
variable {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}

private def read (I : Fin n → ℤ) (v : Bool → R) (s : Word n) : AddMonoidAlgebra R ℤ :=
  ∑ i : Fin n, single (I i) (v (s i))

omit [IsDomain R] in
private theorem read_coeff {I : Fin n → ℤ} (hI : Function.Injective I)
    (v : Bool → R) (s : Word n) (i : Fin n) :
    (read I v s).coeff (I i) = v (s i) := by
  rw [read, coeff_sum, Finsupp.finsetSum_apply, sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hI.ne hji]
  · simp

omit [IsDomain R] in
private theorem diff_ne {I : Fin n → ℤ} (hI : Function.Injective I)
    {v : Bool → R} (hv : Function.Injective v) {s u : Word n} (hne : s ≠ u) :
    read I v s - read I v u ≠ 0 := by
  intro h
  apply hne
  funext i
  apply hv
  rw [← read_coeff hI v s i, ← read_coeff hI v u i, sub_eq_zero.mp h]

omit [IsDomain R] in
private theorem diff_index {I : Fin n → ℤ} {v : Bool → R} {s u : Word n} {k : ℤ}
    (hk : k ∈ (read I v s - read I v u).coeff.support) :
    ∃ i, s i ≠ u i ∧ I i = k := by
  by_contra! h
  rw [Finsupp.mem_support_iff, coeff_sub, Finsupp.sub_apply] at hk
  apply hk
  apply sub_eq_zero.mpr
  simp only [read, coeff_sum, Finsupp.finsetSum_apply, coeff_single, Finsupp.single_apply]
  apply sum_congr rfl
  intro i _
  by_cases he : I i = k
  · have : s i = u i := by
      by_contra hne
      exact h i hne he
    rw [this]
  · simp [he]

omit [IsDomain R] in
private theorem peak {p : AddMonoidAlgebra R ℤ} (hp : p ≠ 0) :
    ∃ a : ℤ, IsGreatest (↑p.coeff.support : Set ℤ) a := by
  have h : p.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr (mt coeff_eq_zero.mp hp)
  exact ⟨_, isGreatest_max' _ h⟩

/-- The top coefficient of a product comes from a unique summand. -/
private theorem peak_mul {p q : AddMonoidAlgebra R ℤ} {a b : ℤ}
    (ha : IsGreatest (↑p.coeff.support : Set ℤ) a)
    (hb : IsGreatest (↑q.coeff.support : Set ℤ) b) :
    IsGreatest (↑(p*q).coeff.support : Set ℤ) (a+b) := by
  constructor
  · have unique : UniqueAdd p.coeff.support q.coeff.support a b := by
      intro i j hi hj eq
      have hi' := ha.2 hi
      have hj' := hb.2 hj
      omega
    rw [mem_coe, Finsupp.mem_support_iff, coeff_mul_add_of_uniqueAdd unique]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp ha.1) (Finsupp.mem_support_iff.mp hb.1)
  · intro k hk
    obtain ⟨i,hi,j,hj,eq⟩ := Finset.mem_add.mp (support_coeff_mul_subset p q hk)
    rw [← eq]
    exact add_le_add (ha.2 hi) (hb.2 hj)

/-- Two different solutions must differ in positions whose exponent shifts
put the two product peaks at the same place. -/
private theorem collision {I J : Fin n → ℤ} (hI : Function.Injective I)
    (hJ : Function.Injective J) {v : Bool → R} (hv : Function.Injective v)
    {f g : AddMonoidAlgebra R ℤ} {a b : ℤ}
    (hf : IsGreatest (↑f.coeff.support : Set ℤ) a)
    (hg : IsGreatest (↑g.coeff.support : Set ℤ) b)
    {s u : Word n} (hne : s ≠ u)
    (eq : read I v s * f + read J v s * g = read I v u * f + read J v u * g) :
    ∃ i j, s i ≠ u i ∧ s j ≠ u j ∧ I i + a = J j + b := by
  obtain ⟨x,hx⟩ := peak (diff_ne hI hv hne)
  obtain ⟨y,hy⟩ := peak (diff_ne hJ hv hne)
  obtain ⟨i,hi,ei⟩ := diff_index hx.1
  obtain ⟨j,hj,ej⟩ := diff_index hy.1
  refine ⟨i,j,hi,hj,?_⟩
  rw [ei,ej]
  have e : (read I v s - read I v u) * f = - ((read J v s - read J v u) * g) := by
    apply eq_neg_of_add_eq_zero_left
    rw [sub_mul, sub_mul, ← add_sub_add_comm, eq, sub_self]
  have exp := peak_mul hx hf
  rw [e, coeff_neg, Finsupp.support_neg] at exp
  exact exp.unique (peak_mul hy hg)

/-- Below the cut the first half distinguishes any two solutions. Above
the cut the last half does. -/
private theorem project (hn : 2 ∣ n) (d t : ℤ) (ht : 0 < t)
    (S : Finset (Word n))
    (hit : ∀ s ∈ S, ∀ u ∈ S, s ≠ u →
      ∃ i j, s i ≠ u i ∧ s j ≠ u j ∧ t * ((i.val:ℤ)+j.val) = d) :
    S.card ≤ 2^(n/2) := by
  have even : n/2+n/2 = n := by omega
  have size : (univ : Finset (Word (n/2))).card = 2^(n/2) := by simp [Word]
  rw [← size]
  by_cases cut : d < t * (n:ℤ)
  · let first : Fin (n/2) → Fin n := fun i => ⟨i.val, by omega⟩
    apply card_le_card_of_injOn (fun s : Word n => s ∘ first) (fun _ _ => mem_univ _)
    intro s hs u hu he
    by_contra hne
    have h (i : Fin n) (hi : s i ≠ u i) : n/2 ≤ i.val := by
      by_contra! hlt
      exact hi (congrFun he ⟨i.val,hlt⟩)
    obtain ⟨i,j,hi,hj,eq⟩ := hit s hs u hu hne
    have le : (n:ℤ) ≤ (i.val:ℤ) + j.val := by
      have := h i hi
      have := h j hj
      omega
    exact cut.not_ge (eq ▸ mul_le_mul_of_nonneg_left le ht.le)
  · let last : Fin (n/2) → Fin n := fun i => ⟨i.val+n/2, by omega⟩
    apply card_le_card_of_injOn (fun s : Word n => s ∘ last) (fun _ _ => mem_univ _)
    intro s hs u hu he
    by_contra hne
    have h (i : Fin n) (hi : s i ≠ u i) : i.val < n/2 := by
      by_contra! hge
      let ii : Fin (n/2) := ⟨i.val-n/2,by omega⟩
      have ei : last ii = i := Fin.ext (Nat.sub_add_cancel hge)
      exact hi (by simpa only [Function.comp_apply, ei] using congrFun he ii)
    obtain ⟨i,j,hi,hj,eq⟩ := hit s hs u hu hne
    have lt : (i.val:ℤ) + j.val < n := by
      have := h i hi
      have := h j hj
      omega
    exact cut (eq ▸ mul_lt_mul_of_pos_left lt ht)

end WordEquation

open WordEquation in
/-- For fixed Laurent multipliers, binary words on opposite arithmetic
progressions that give a prescribed sum inject into half-length words. -/
theorem half_solutions {n : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    (hn : 2 ∣ n) (a b : ℤ) (t : ℕ) (ht : 0 < t)
    (v : Bool → R) (hv : Function.Injective v)
    (f g h : AddMonoidAlgebra R ℤ) (hne : f ≠ 0 ∨ g ≠ 0)
    (S : Finset (Word n))
    (hs : ∀ s ∈ S, (∑ i : Fin n, single (a-(t:ℤ)*(i.val:ℤ)) (v (s i))) * f +
      (∑ i : Fin n, single (b+(t:ℤ)*(i.val:ℤ)) (v (s i))) * g = h) :
    S.card ≤ 2^(n/2) := by
  let I : Fin n → ℤ := fun i => a - (t:ℤ)*i.val
  let J : Fin n → ℤ := fun i => b + (t:ℤ)*i.val
  have pos : (0:ℤ) < t := by omega
  have hI : Function.Injective I := by
    intro i j e
    have t' := mul_left_cancel₀ pos.ne' (sub_right_inj.mp e)
    exact Fin.ext (Int.ofNat_inj.mp t')
  have hJ : Function.Injective J := by
    intro i j e
    have t' := mul_left_cancel₀ pos.ne' (add_left_cancel e)
    exact Fin.ext (Int.ofNat_inj.mp t')
  change ∀ s ∈ S, read I v s * f + read J v s * g = h at hs
  by_cases hf : f = 0
  · refine le_trans (card_le_one.mpr ?_) Nat.one_le_two_pow
    intro s hs' u hu'
    by_contra hsu
    have e := (hs s hs').trans (hs u hu').symm
    have eq : (read J v s - read J v u) * g = 0 := by
      rw [sub_mul, sub_eq_zero]
      simpa only [hf, mul_zero, zero_add] using e
    exact mul_ne_zero (diff_ne hJ hv hsu) (hne.resolve_left (not_not.mpr hf)) eq
  by_cases hg : g = 0
  · refine le_trans (card_le_one.mpr ?_) Nat.one_le_two_pow
    intro s hs' u hu'
    by_contra hsu
    have e := (hs s hs').trans (hs u hu').symm
    have eq : (read I v s - read I v u) * f = 0 := by
      rw [sub_mul, sub_eq_zero]
      simpa only [hg, mul_zero, add_zero] using e
    exact mul_ne_zero (diff_ne hI hv hsu) hf eq
  obtain ⟨x,hx⟩ := peak hf
  obtain ⟨y,hy⟩ := peak hg
  apply project hn (a+x-(b+y)) t pos
  intro s hs' u hu' hsu
  obtain ⟨i,j,hi,hj,eq⟩ := collision hI hJ hv hx hy hsu ((hs s hs').trans (hs u hu').symm)
  refine ⟨i,j,hi,hj,?_⟩
  dsimp only [I,J] at eq
  rw [mul_add]
  omega

end Diffraction.General

