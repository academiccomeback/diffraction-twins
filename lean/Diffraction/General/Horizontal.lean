import Diffraction.General.HorizontalCertificate
import Diffraction.General.Count
import Diffraction.General.CountHalf

/-! Existence of a horizontal word for the arbitrary-budget construction. -/

set_option autoImplicit false
noncomputable section
namespace Diffraction.General
open Finset

namespace Horizontal
variable {n : ℕ}

private def bit (b : Bool) : ZMod 2 := 1 + if b then 1 else 0

private theorem bit_injective : Function.Injective bit := by
  intro a b h
  have he := add_left_cancel h
  cases a <;> cases b <;> simp_all

private theorem residue_bit (b : Bool) (j : ℤ) :
    residue (1 + if b then AddMonoidAlgebra.single j 1 else 0) = bit b := by
  cases b <;> simp [bit, residue_monomial]

private theorem forward (d : Word n) :
    reduce (horiz d) =
      ∑ i : Fin n, AddMonoidAlgebra.single (0+(12:ℕ)*(i.val:ℤ)) (bit (d i)) := by
  simp only [horiz, map_sum, reduce, AddMonoidAlgebra.mapRingHom_single, residue_bit, zero_add]
  norm_num

private theorem backward (d : Word n) :
    reduce (horizR d) =
      ∑ i : Fin n, AddMonoidAlgebra.single (12*((n:ℤ)-1)-(12:ℕ)*(i.val:ℤ)) (bit (d i)) := by
  simp only [horizR, map_sum, reduce, AddMonoidAlgebra.mapRingHom_single, residue_bit]
  refine sum_congr rfl (fun i _ => ?_)
  rw [show 12*(i.rev.val:ℤ) = 12*((n:ℤ)-1)-(12:ℕ)*(i.val:ℤ) by rw [Fin.val_rev]; omega]

theorem bad_bound (hn : 2 ∣ n) (c : Certificate) (S : Finset (Word n))
    (hs : ∀ d ∈ S, bad c d) : S.card ≤ 2^(n/2) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨d,hd⟩
  · simp
  refine half_solutions hn (12*((n:ℤ)-1)) 0 12 (by decide) bit bit_injective
    c.1 c.2.1 c.2.2 (hs d hd).1 S ?_
  intro s h
  rw [← backward, ← forward]
  exact (hs s h).2

end Horizontal

open Horizontal in
/-- A horizontal word with zero endpoints forces more than k output columns
from every nontrivial allowed pair of sparse inputs. -/
theorem horizontal_exists (k : ℕ) (hk : 0 < k) :
    ∃ d : Word (1024*k), Ends d false ∧ HGood k d := by
  have budget := Packing.horizontal_budget hk
  have size : Fintype.card ↥(alphabet (1024*k)) < 25*k*2^11 := by
    rw [alphabet_card (by omega)]
    exact budget.1
  have gap : (11+2)*(25*k)+(1024*k)/2 < 1024*k-2 := by omega
  obtain ⟨d,hd,avoid⟩ := avoid_sparse false (decode (1024*k)) bad size gap
    (bad_bound (by omega))
  exact ⟨d,hd,good_of_avoid avoid⟩


open Horizontal in
theorem horizontal_failure (k : ℕ) (hk : 0 < k) (S : Finset (Word (1024*k)))
    (fail : ∀ d ∈ S, ¬ HGood k d) : S.card ≤ 2^(837*k) := by
  have size : Fintype.card ↥(alphabet (1024*k)) < 25*k*2^11 := by
    rw [alphabet_card (by omega)]
    exact (Packing.horizontal_budget hk).1
  rw [show 837*k = (11+2)*(25*k)+(1024*k)/2 by omega]
  refine sparse_failure (decode (1024*k)) bad size (bad_bound (by omega)) S ?_
  exact fun d hd av => fail d hd (good_of_avoid av)

end Diffraction.General
