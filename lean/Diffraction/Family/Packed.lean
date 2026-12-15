import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace Diffraction.Family.Packed
open Polynomial Finset

abbrev F := Polynomial (ZMod 2)

/-! A binary polynomial is stored as a natural number, leaving seven empty
bits between its entries. Thus a single ordinary multiplication accumulates
each convolution coefficient separately if the total degree is below 255. -/

noncomputable def lift (p : F) : ℕ[X] := ∑ i ∈ p.support, X^i

noncomputable def code (p : F) : ℕ := (lift p).eval 256

def mono (k : ℕ) := 1 <<< (8*k)
def mask (k : ℕ) := (mono k - 1)/255
def mul (p q : ℕ) := (p*q) &&& mask 255
def wt (p : ℕ) := p % 255

theorem digits {p : ℕ[X]} (h : ∀ i, p.coeff i < 256) (k : ℕ) :
    (p.eval 256 >>> (8*k)) % 256 = p.coeff k := by
  have split (q : ℕ[X]) : q.eval 256 = 256 * q.divX.eval 256 + q.coeff 0 := by
    simpa using (congrArg (eval 256) (X_mul_divX_add q)).symm
  rw [Nat.shiftRight_eq_div_pow, pow_mul, show 2^8 = 256 by rfl]
  induction k generalizing p with
  | zero =>
    rw [pow_zero, Nat.div_one, split p, Nat.mul_add_mod, Nat.mod_eq_of_lt (h _)]
  | succ k ih =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul, split p, Nat.add_comm, Nat.add_mul_div_left _ _ (by decide),
      Nat.div_eq_of_lt (h _), Nat.zero_add, ih (p := p.divX) (by simpa [coeff_divX] using fun i => h (i+1)),
      coeff_divX]

theorem digit_bit {p : ℕ[X]} (h : ∀ i, p.coeff i < 256) (k i : ℕ) (hi : i < 8) :
    (p.eval 256).testBit (8*k+i) = (p.coeff k).testBit i := by
  rw [← digits h k, show 256 = 2^8 by rfl, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp [hi]

theorem val_two (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x
  decide

theorem lift_coeff (p : F) (k : ℕ) : (lift p).coeff k = (p.coeff k).val := by
  rcases val_two (p.coeff k) with e | e <;>
    simp [lift, finsetSum_coeff, coeff_X_pow, mem_support_iff, e, ZMod.val_one]

theorem lift_degree (p : F) : (lift p).natDegree ≤ p.natDegree := by
  exact natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
    rw [lift_coeff, coeff_eq_zero_of_natDegree_lt hi, ZMod.val_zero]

theorem map_lift (p : F) : (lift p).map (Nat.castRingHom (ZMod 2)) = p := by
  ext i
  rw [coeff_map, lift_coeff]
  exact ZMod.natCast_zmod_val (p.coeff i)

theorem code_sum (p : F) : code p = ∑ i ∈ p.support, 256^i := by
  simp [code, lift, eval_finsetSum]

theorem code_bit (p : F) (k : ℕ) :
    (code p).testBit k = decide (k%8 = 0 ∧ p.coeff (k/8) = 1) := by
  have h : ∀ i, (lift p).coeff i < 256 := fun i => by
    rw [lift_coeff]
    exact lt_trans (ZMod.val_lt _) (by decide)
  have e := digit_bit h (k/8) (k%8) (by omega)
  rw [show 8 * (k / 8) + k % 8 = k by omega, lift_coeff] at e
  rw [code, e]
  rcases val_two (p.coeff (k/8)) with f | f
  · simp [f]
  · rw [f, ZMod.val_one, show (1 : ℕ) = 2^0 by rfl, Nat.testBit_two_pow]
    simp [eq_comm]

theorem code_bit' (p : F) (k : ℕ) :
    (code p).testBit (8*k) = decide (p.coeff k = 1) := by
  simp [code_bit]

theorem code_inj : Function.Injective code := by
  intro p q h
  ext i
  have t := congrArg (fun a : ℕ => a.testBit (8*i)) h
  simp only [code_bit'] at t
  rcases val_two (p.coeff i) with e | e <;> rcases val_two (q.coeff i) with f | f <;>
    simp_all

@[simp] theorem code_zero : code 0 = 0 := by simp [code_sum]
@[simp] theorem code_xpow (k : ℕ) : code (X ^ k) = mono k := by
  simp [code_sum, mono, Nat.shiftLeft_eq, pow_mul]
@[simp] theorem code_one : code 1 = 1 := by simpa [mono] using code_xpow 0

theorem code_add (p q : F) : code (p+q) = code p ^^^ code q := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor, code_bit, code_bit, code_bit, coeff_add]
  by_cases h : k % 8 = 0
  · rcases val_two (p.coeff (k/8)) with e | e <;> rcases val_two (q.coeff (k/8)) with f | f <;>
      simp [e, f, h, CharTwo.add_self_eq_zero]
  · simp [h]

theorem mono_pow (k : ℕ) : mono k = 256^k := by
  rw [mono, Nat.shiftLeft_eq, one_mul, pow_mul]
  rfl

noncomputable def bar (k : ℕ) : F := ∑ i ∈ range k, X^i

theorem bar_coeff (n k : ℕ) : (bar n).coeff k = if k < n then 1 else 0 := by
  simp [bar, finsetSum_coeff, coeff_X_pow]

@[simp] theorem bar_support (n : ℕ) : (bar n).support = range n := by
  ext
  simp [mem_support_iff, bar_coeff]

theorem mask_sum (k : ℕ) : mask k = ∑ i ∈ range k, 256^i := by
  have h : 256^k = (∑ i ∈ range k, 256^i) * 255 + 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, pow_succ, ih]
      ring
  rw [mask, mono_pow, h, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by decide)]

@[simp] theorem code_bar (k : ℕ) : code (bar k) = mask k := by
  rw [code_sum, bar_support, mask_sum]

theorem mask_bit (n k : ℕ) : (mask n).testBit k = decide (k%8 = 0 ∧ k/8 < n) := by
  rw [← code_bar, code_bit, bar_coeff]
  by_cases h : k/8 < n <;> simp [h]

theorem code_mul (p q : F) (h : p.natDegree + q.natDegree < 255) :
    code (p*q) = mul (code p) (code q) := by
  have small : ∀ i, (lift p * lift q).coeff i < 256 := by
    intro i
    by_cases hi : i < 255
    · rw [coeff_mul]
      refine lt_of_le_of_lt (sum_le_card_nsmul _ _ 1 (fun x _ => ?_)) ?_
      · rw [lift_coeff, lift_coeff]
        exact Nat.mul_le_mul (Nat.le_of_lt_succ (ZMod.val_lt _))
          (Nat.le_of_lt_succ (ZMod.val_lt _))
      · rw [Finset.Nat.card_antidiagonal, smul_eq_mul, Nat.mul_one]
        omega
    · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_mul_le.trans (Nat.add_le_add
        (lift_degree p) (lift_degree q))).trans_lt (lt_of_lt_of_le h (by omega)))]
      decide
  apply Nat.eq_of_testBit_eq
  intro k
  rw [mul, Nat.testBit_and, mask_bit, code_bit]
  by_cases hk : k / 8 < 255
  · by_cases ht : k % 8 = 0
    · have ff : (lift p * lift q).map (Nat.castRingHom (ZMod 2)) = p*q := by
        simp [Polynomial.map_mul, map_lift]
      rw [← ff, coeff_map, code, code, ← eval_mul, ← show 8*(k/8)+0=k by omega]
      rw [digit_bit small _ _ (by decide), Nat.testBit_zero]
      have ef (m : ℕ) : (Nat.castRingHom (ZMod 2)) m = 1 ↔ m % 2 = 1 := by
        rw [← ZMod.val_eq_one (by decide : 1 < 2)]
        exact congrArg (· = 1) (ZMod.val_natCast 2 m) |>.to_iff
      simp only [ef]
      simp [hk]
    · simp [ht]
  · have bound : (p*q).natDegree < k/8 := lt_of_le_of_lt natDegree_mul_le (by omega)
    simp [hk, coeff_eq_zero_of_natDegree_lt bound]

theorem code_wt (p : F) (h : p.natDegree < 254) : wt (code p) = p.support.card := by
  have meq (s : Finset ℕ) : (∑ i ∈ s, 256^i) ≡ s.card [MOD 255] := by
    induction s using Finset.induction_on with
    | empty => simp [Nat.ModEq]
    | @insert a s ha ih =>
      rw [sum_insert ha, card_insert_of_notMem ha, add_comm s.card]
      exact (show 256^a ≡ 1 [MOD 255] by
        simpa using Nat.ModEq.pow a (show 256 ≡ 1 [MOD 255] by decide)).add ih
  have size : p.support.card < 255 := by
    have sub : p.support ⊆ range 254 := fun i hi => mem_range.mpr
      ((le_natDegree_of_ne_zero (mem_support_iff.mp hi)).trans_lt h)
    simpa using (card_le_card sub).trans_lt (by simp : (range 254).card < 255)
  rw [wt, code_sum]
  exact Eq.trans (meq p.support) (Nat.mod_eq_of_lt size)

theorem code_lt {p : F} {d : ℕ} : code p < mono d ↔ ∀ i, d ≤ i → p.coeff i = 0 := by
  constructor
  · intro h i hi
    rcases val_two (p.coeff i) with e | e
    · exact e
    · have t : (code p).testBit (8*i) = true := by simp [code_bit', e]
      rw [mono, Nat.shiftLeft_eq, Nat.one_mul] at h
      exact False.elim ((lt_irrefl _)
        ((Nat.ge_two_pow_of_testBit t).trans_lt (h.trans_le
          (Nat.pow_le_pow_right (by decide) (by omega)))))
  · intro h
    have sub : p.support ⊆ range d := by
      intro i hi
      exact mem_range.mpr (lt_of_not_ge (fun e => mem_support_iff.mp hi (h i e)))
    rw [code_sum]
    apply lt_of_le_of_lt (sum_le_sum_of_subset sub)
    rw [← mask_sum, mask]
    have t : 0 < mono d := by rw [mono_pow]; exact Nat.pow_pos (by decide)
    exact (Nat.div_le_self _ _).trans_lt (by omega)

theorem code_lt_iff {p : F} {d : ℕ} (hd : 0 < d) :
    code p < mono d ↔ p.natDegree < d := by
  rw [code_lt, ← Nat.le_sub_one_iff_lt hd, natDegree_le_iff_coeff_eq_zero]
  exact forall_congr' (fun i => imp_congr_left (by omega))

theorem code_shift (p : F) (k : ℕ) : code (p * X^k) = code p <<< (8*k) := by
  have hs : lift (p*X^k) = lift p * X^k := by
    ext i
    rw [lift_coeff, coeff_mul_X_pow', coeff_mul_X_pow', lift_coeff]
    split <;> simp
  rw [code, hs, eval_mul, eval_pow, eval_X, code, Nat.shiftLeft_eq, pow_mul]
  rfl

noncomputable def unpack (n : ℕ) : F := ∑ i ∈ range 255, if n.testBit (8*i) then X^i else 0

theorem unpack_coeff (n k : ℕ) :
    (unpack n).coeff k = if k < 255 ∧ n.testBit (8*k) then 1 else 0 := by
  simp only [unpack, finsetSum_coeff, apply_ite (fun p : F => p.coeff k), coeff_X_pow, coeff_zero]
  by_cases h : k < 255
  · rw [sum_eq_single k]
    · simp [h]
    · intro i _ hi
      simp [Ne.symm hi]
    · simp [h]
  · rw [sum_eq_zero]
    · simp [h]
    · intro i hi
      simp [ne_of_gt ((mem_range.mp hi).trans_le (le_of_not_gt h))]

theorem code_unpack (n : ℕ) : code (unpack n) = n &&& mask 255 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [code_bit, unpack_coeff, Nat.testBit_and, mask_bit]
  by_cases hi : i%8 = 0
  · rw [show 8*(i/8)=i by omega]
    by_cases h : i/8 < 255 <;> simp [h, hi]
  · simp [hi]

