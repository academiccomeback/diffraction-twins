import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Kernel size for an equation in a binary word and its reversal.
An arbitrary common offset and Laurent denominators can be absorbed into
the two multipliers. The stride is retained. Each half contains n bits. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.HalfWord
open Polynomial Finset
variable {K : Type*} [Field K] {n t : ℕ}
abbrev Bits (n : ℕ) := Fin n → Bool

def read (K : Type*) [Field K] (t : ℕ) (u : Bits n) : K[X] :=
  ∑ i : Fin n, if u i then X^(t*i.val) else 0

theorem bit (ht : 0 < t) (u : Bits n) (i : Fin n) :
    (read K t u).coeff (t*i.val) = if u i then 1 else 0 := by
  unfold read
  rw [finsetSum_coeff, sum_eq_single i]
  · split <;> simp
  · intro j _ hji
    have ne : t*i.val ≠ t*j.val := by
      intro h
      exact hji (Fin.ext (Nat.eq_of_mul_eq_mul_left ht h).symm)
    split <;> simp [coeff_X_pow, ne]
  · simp

theorem read_injective (ht : 0 < t) :
    Function.Injective (read K t (n := n)) := by
  intro u v huv
  funext i
  have g := congrArg (fun p : K[X] => p.coeff (t*i.val)) huv
  change (read K t u).coeff _ = (read K t v).coeff _ at g
  rw [bit ht, bit ht] at g
  cases e : u i <;> cases f : v i <;> simp_all

theorem read_short (ht : 0 < t) (hn : 0 < n) (u : Bits n) :
    (read K t u).natDegree < t*n := by
  have htn := Nat.mul_pos ht hn
  suffices (read K t u).natDegree ≤ t*n-1 by omega
  rw [natDegree_le_iff_coeff_eq_zero]
  intro l hl
  unfold read
  rw [finsetSum_coeff]
  refine sum_eq_zero (fun i _ => ?_)
  have h₁ := Nat.mul_lt_mul_of_pos_left i.isLt ht
  have ne : l ≠ t*i.val := by omega
  split <;> simp [coeff_X_pow, ne]

def rev (u : Bits n) : Bits n := fun i => u i.rev

theorem twice (u : Bits n) : rev (rev u) = u := by
  funext i
  simp [rev]

def encode (K : Type*) [Field K] (t : ℕ) (u v : Bits n) : K[X] :=
  read K t u + X^(t*n)*read K t v

def lhs (t : ℕ) (a b : K[X]) (u v : Bits n) : K[X] :=
  a*encode K t u v + b*encode K t (rev v) (rev u)

/-- If a has the larger degree, equal low halves force equal high halves. -/
theorem low_determines (ht : 0 < t) (hn : 0 < n) {a b : K[X]} (ha : a ≠ 0)
    (dom : b.natDegree ≤ a.natDegree) {u v w : Bits n}
    (eq : lhs t a b u v = lhs t a b u w) : v = w := by
  by_contra ne
  have nd : read K t v - read K t w ≠ 0 :=
    sub_ne_zero.mpr (fun h => ne (read_injective ht h))
  have e : a*X^(t*n)*(read K t v - read K t w) =
      b*(read K t (rev w) - read K t (rev v)) := by
    unfold lhs encode at eq
    linear_combination eq
  have h := congrArg Polynomial.natDegree e
  change (a*X^(t*n)*(read K t v - read K t w)).natDegree =
      (b*(read K t (rev w) - read K t (rev v))).natDegree at h
  have hx : (X:K[X])^(t*n) ≠ 0 := pow_ne_zero _ X_ne_zero
  rw [natDegree_mul (mul_ne_zero ha hx) nd, natDegree_mul ha hx, natDegree_X_pow] at h
  have q := @Polynomial.natDegree_mul_le K _ b (read K t (rev w) - read K t (rev v))
  have r := natDegree_sub_le (read K t (rev w)) (read K t (rev v))
  have o := read_short (K:=K) ht hn (rev w)
  have p := read_short (K:=K) ht hn (rev v)
  omega

theorem half_bound (ht : 0 < t) (hn : 0 < n) {a b c : K[X]} (h : a ≠ 0 ∨ b ≠ 0)
    (S : Finset (Bits n × Bits n))
    (sat : ∀ q ∈ S, lhs t a b q.1 q.2 = c) :
    S.card ≤ 2^n := by
  have size : (univ : Finset (Bits n)).card = 2^n := by
    simp [Bits]
  rw [← size]
  by_cases first : a ≠ 0 ∧ b.natDegree ≤ a.natDegree
  · apply card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _)
    rintro ⟨u,v⟩ hx ⟨u',w⟩ hy eq
    change u = u' at eq
    subst u'
    exact Prod.ext rfl (low_determines ht hn first.1 first.2
      ((sat (u,v) hx).trans (sat (u,w) hy).symm))
  · have hb : b ≠ 0 := by
      intro z
      exact first ⟨h.resolve_right (by simp [z]), by simp [z]⟩
    have dom : a.natDegree ≤ b.natDegree := by
      by_cases ha : a = 0
      · simp [ha]
      · exact le_of_not_ge (fun he => first ⟨ha,he⟩)
    have swap (u v : Bits n) : lhs t b a (rev v) (rev u) = lhs t a b u v := by
      simp [lhs, twice, add_comm]
    apply card_le_card_of_injOn Prod.snd (fun _ _ => mem_univ _)
    rintro ⟨u,v⟩ hx ⟨w,v'⟩ hy eq
    change v = v' at eq
    subst v'
    have e : lhs t b a (rev v) (rev u) = lhs t b a (rev v) (rev w) := by
      rw [swap,swap]
      exact (sat (u,v) hx).trans (sat (w,v) hy).symm
    have r := congrArg rev (low_determines ht hn hb dom e)
    rw [twice,twice] at r
    exact Prod.ext r rfl

end Diffraction.HalfWord
