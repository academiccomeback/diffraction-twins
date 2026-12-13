import Diffraction.HalfWord
import Diffraction.Packing
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The common obstruction count and the final error estimate.
The inputs of the first lemma are indexed by sorted address lists as in
the paper. Assigning an equation to each list and reducing the horizontal
matrix modulo 2 are mathematical steps outside this lemma. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Coding
open Polynomial Finset HalfWord Packing

theorem equation_cover {K : Type*} [Field K] {n t m b : ℕ} (ht : 0 < t) (hn : 0 < n)
    (S : Finset (Positions m (2^b))) (hs : ∀ p ∈ S, Monotone p)
    (a d e : Positions m (2^b) → K[X]) (nonzero : ∀ p ∈ S, a p ≠ 0 ∨ d p ≠ 0)
    (bad : Positions m (2^b) → Finset (Bits n × Bits n))
    (sat : ∀ p ∈ S, ∀ q ∈ bad p, lhs t (a p) (d p) q.1 q.2 = e p) :
    (S.biUnion bad).card ≤ 2^((b+2)*m+n) := by
  apply union_bound _ _ _ _ (count b S hs)
  intro p hp
  exact half_bound ht hn (nonzero p hp) (bad p) (sat p hp)

theorem survivor {α : Type*} (D E : Finset α) {a b : ℕ}
    (hD : 2^b ≤ D.card) (hE : E.card ≤ 2^a) (gap : a < b) :
    ∃ t ∈ D, t ∉ E := by
  by_contra! all
  have h : D ⊆ E := fun _ hx => all _ hx
  have lt : (2:ℕ)^a < 2^b := Nat.pow_lt_pow_right (by decide) gap
  exact (not_le.mpr lt) (hD.trans ((card_le_card h).trans hE))

theorem cross_expansion {R : Type*} [CommRing R] (p pr a ar b br x xr y yr : R)
    (same : a*ar = b*br) :
    (p*a+x)*(pr*ar+xr) - (p*b+y)*(pr*br+yr) =
      pr*(ar*x-br*y) + p*(a*xr-b*yr) + (x*xr-y*yr) := by
  linear_combination p * pr * same

theorem integer_energy {ι : Type*} (s : Finset ι) (a : ι → ℤ) :
    (∑ i ∈ s, |a i|) ≤ ∑ i ∈ s, (a i)^2 := by
  refine Finset.sum_le_sum fun i _ => ?_
  have h := sq_abs (a i)
  by_cases n : |a i| = 0
  · rw [n]; exact sq_nonneg _
  · have z : 0 ≤ |a i| := abs_nonneg _
    have p : 1 ≤ |a i| := by omega
    nlinarith

theorem many_columns {ι : Type*} (s : Finset ι) (amount : ι → ℤ)
    (k : ℕ) (hk : 0 < k) (hs : k < s.card) (hm : ∀ i ∈ s, 4*(k:ℤ) < amount i) :
    4*(k:ℤ)^2 < ∑ i ∈ s, amount i := by
  have h := Finset.sum_le_sum (s:=s) (f:=fun _ => 4*(k:ℤ)) (g:=amount)
    (fun i hi => (hm i hi).le)
  simp only [sum_const, nsmul_eq_mul] at h
  have sm : (k:ℤ) < s.card := by omega
  have kp : 0 < (k:ℤ) := by omega
  nlinarith

theorem squared_margin {ι : Type*} (s : Finset ι) (linear small : ι → ℤ) (k : ℕ)
    (hl : 4*(k:ℤ)^2 < ∑ i ∈ s, |linear i|)
    (hs : (∑ i ∈ s, |small i|) ≤ 2*(k:ℤ)^2) :
    2*(k:ℤ)^2 < ∑ i ∈ s, (linear i + small i)^2 := by
  have tri : (∑ i ∈ s, |linear i|) ≤
      ∑ i ∈ s, (|linear i + small i| + |small i|) := by
    refine Finset.sum_le_sum fun i _ => ?_
    simpa only [add_neg_cancel_right,abs_neg] using abs_add_le (linear i + small i) (-small i)
  rw [sum_add_distrib] at tri
  have bound := integer_energy s (fun i => linear i + small i)
  linarith

end Diffraction.Coding
