import Diffraction.Family.Packed
import Mathlib.FieldTheory.Finite.Extension

set_option autoImplicit false
namespace Diffraction.Family.Packed
open Polynomial


/-! Irreducibility certificates for sparse binary polynomials.
The helper for modular multiplication needs only preserve residue classes.
Its quotient estimate and the final inverse are untrusted hints. -/

def bounded (d n : ℕ) : Bool := (n &&& mask 255 == n) && (n < mono (d+1))

theorem bounded_ok {d n : ℕ} (h : bounded d n) :
    code (unpack n) = n ∧ (unpack n).natDegree ≤ d := by
  simp only [bounded, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have hn := (code_unpack n).trans h.1
  exact ⟨hn, Nat.le_of_lt_succ ((code_lt_iff (Nat.succ_pos _)).mp (hn.symm ▸ h.2))⟩

noncomputable def drop (k : ℕ) (p : F) : F := (fun a : F => a.divX)^[k] p

theorem drop_coeff (k : ℕ) (p : F) (i : ℕ) : (drop k p).coeff i = p.coeff (k+i) := by
  induction k generalizing i with
  | zero => simp [drop]
  | succ k ih =>
    rw [drop, Function.iterate_succ_apply']
    change ((drop k p).divX).coeff i = _
    rw [coeff_divX, ih, show k+(i+1) = k+1+i by omega]

theorem code_drop (k : ℕ) (p : F) : code (drop k p) = code p >>> (8*k) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_shiftRight, code_bit, code_bit, drop_coeff]
  simp [show (8*k+i)/8=k+i/8 by omega]

theorem drop_le (k : ℕ) (p : F) : (drop k p).natDegree ≤ p.natDegree-k := by
  exact natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
    rw [drop_coeff]
    exact coeff_eq_zero_of_natDegree_lt (by omega)

def mprod (d p hint a b : ℕ) :=
  let x := mul a b
  x ^^^ mul p ((mul x hint) >>> (16*d))

theorem mprod_ok {d : ℕ} (hd : d ≤ 84) {p hint a b : F}
    (hp : p.natDegree ≤ d) (hi : hint.natDegree ≤ d)
    (ha : a.natDegree ≤ d) (hb : b.natDegree ≤ d) :
    ∃ q : F, mprod d (code p) (code hint) (code a) (code b) = code (a*b+p*q) := by
  refine ⟨drop (2*d) (a*b*hint), ?_⟩
  have hab : (a*b).natDegree ≤ d+d := natDegree_mul_le.trans (Nat.add_le_add ha hb)
  have ht : (a*b*hint).natDegree ≤ d+d+d := natDegree_mul_le.trans (Nat.add_le_add hab hi)
  have hl := drop_le (2*d) (a*b*hint)
  rw [mprod, code_add, code_mul p _ (by omega), code_drop, code_mul (a*b) _ (by omega),
    code_mul a b (by omega), show 8*(2*d)=16*d by omega]

def checkFrob (d p hint inv : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, acc => mprod d p hint acc inv == 1
  | n+1, x, acc =>
    let y := mprod d p hint x x
    let b := mprod d p hint acc (y ^^^ 256)
    (y < mono (d+1)) && (b < mono (d+1)) && checkFrob d p hint inv n y b

private theorem frob_dvd {f : F} (hf : Irreducible f) :
    f ∣ X^((2 : ℕ)^f.natDegree) + X := by
  simpa only [Nat.card_zmod, CharTwo.sub_eq_add] using
    (Irreducible.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X hf).mp dvd_rfl

theorem code_X : code X = 256 := by
  simpa [mono] using code_xpow 1

private theorem frob_pow {f x : F} {k : ℕ}
    (h : f ∣ x + X^((2 : ℕ)^k)) : f ∣ x*x + X^((2 : ℕ)^(k+1)) := by
  rw [pow_succ, pow_mul, sq, ← show (x+X^((2 : ℕ)^k)) * (x+X^((2 : ℕ)^k)) =
      x*x+X^((2 : ℕ)^k)*X^((2 : ℕ)^k) by
        rw [mul_add, add_mul, add_mul, mul_comm (X ^ ((2 : ℕ)^k)) x, add_assoc, ← add_assoc
          (x * X ^ ((2 : ℕ) ^ k)), CharTwo.add_self_eq_zero, zero_add]]
  exact dvd_mul_of_dvd_left h _

private theorem frob_ok {d : ℕ} (hd : d ≤ 84) (hd' : 0 < d) {p hint inv f : F}
    (hp : p.natDegree ≤ d) (hi : hint.natDegree ≤ d) (hi' : inv.natDegree ≤ d)
    (hf : Irreducible f) (hp' : f ∣ p)
    {n k : ℕ} (hn : f.natDegree ≤ n+k) {x a : F}
    (hx : x.natDegree ≤ d) (ha : a.natDegree ≤ d)
    (hx' : f ∣ x + X^((2 : ℕ)^k)) (ha' : f.natDegree ≤ k → f ∣ a)
    (hc : checkFrob d (code p) (code hint) (code inv) n (code x) (code a)) : False := by
  induction n generalizing k x a with
  | zero =>
    obtain ⟨q,hq⟩ := mprod_ok hd hp hi ha hi'
    rw [checkFrob, hq, beq_iff_eq, ← code_one] at hc
    have hdiv := dvd_add (dvd_mul_of_dvd_left (ha' (by omega)) inv) (dvd_mul_of_dvd_left hp' q)
    rw [code_inj hc] at hdiv
    exact hf.not_isUnit (isUnit_iff_dvd_one.mpr hdiv)
  | succ n ih =>
    obtain ⟨q,hq⟩ := mprod_ok hd hp hi hx hx
    let y := x*x+p*q
    change _ = code y at hq
    simp only [checkFrob, hq, Bool.and_eq_true, decide_eq_true_eq] at hc
    have hy := (code_lt_iff (Nat.succ_pos d)).mp hc.1.1
    have hye : (y+X).natDegree ≤ d :=
      (natDegree_add_le _ _).trans (max_le (by omega) (by rw [natDegree_X]; omega))
    have hy' : f ∣ y + X^((2 : ℕ)^(k+1)) := by
      rw [show y = x*x+p*q by rfl, add_right_comm]
      exact dvd_add (frob_pow hx') (dvd_mul_of_dvd_left hp' _)
    obtain ⟨r, hr⟩ := mprod_ok hd hp hi ha hye
    rw [← code_X, ← code_add, hr] at hc
    refine ih (k := k+1) (x := y) (a := a*(y+X)+p*r) (by omega)
      (Nat.le_of_lt_succ hy)
      (Nat.le_of_lt_succ ((code_lt_iff (Nat.succ_pos _)).mp hc.1.2)) hy' ?_ hc.2
    intro h
    refine dvd_add ?_ (dvd_mul_of_dvd_left hp' _)
    by_cases hh : f.natDegree ≤ k
    · exact dvd_mul_of_dvd_left (ha' hh) _
    · have hfk : f.natDegree = k+1 := by omega
      have hdvd := frob_dvd hf
      rw [hfk] at hdvd
      refine dvd_mul_of_dvd_right ?_ _
      simpa only [add_assoc, ← add_assoc (X ^ ((2 : ℕ)^(k+1)) : F),
        CharTwo.add_self_eq_zero, zero_add] using dvd_add hy' hdvd

def primeTest (d p hint inv : ℕ) : Bool :=
  (0 < d) && (d ≤ 84) && bounded d p && (mono d ≤ p) && bounded d hint && bounded d inv &&
    checkFrob d p hint inv (d/2) 256 1

theorem primeTest_ok {d n hi inv : ℕ} (h : primeTest d n hi inv) :
    code (unpack n) = n ∧ (unpack n).natDegree = d ∧ Irreducible (unpack n) := by
  simp only [primeTest, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hd',hd⟩,hn⟩,hle⟩,hb⟩,hc⟩,ht⟩ := h
  obtain ⟨cp,hp⟩ := bounded_ok hn
  obtain ⟨ch,hh⟩ := bounded_ok hb
  obtain ⟨ci,hi'⟩ := bounded_ok hc
  have he : (unpack n).natDegree = d := by
    rw [← cp, ← not_lt, code_lt_iff hd'] at hle
    omega
  refine ⟨cp, he, irreducible_iff.mpr ⟨?_, ?_⟩⟩
  · intro hu
    rw [natDegree_eq_zero_of_isUnit hu] at he
    omega
  intro a b hab
  by_contra! hu
  have hne : unpack n ≠ 0 := by
    intro e
    rw [e, natDegree_zero] at he
    omega
  rw [hab] at hne
  obtain ⟨ha,hb'⟩ := mul_ne_zero_iff.mp hne
  rw [hab, natDegree_mul ha hb'] at he
  have have_small : ∃ f : F, Irreducible f ∧ f ∣ unpack n ∧ f.natDegree ≤ d/2 := by
    by_cases ha' : a.natDegree ≤ d/2
    · obtain ⟨f,hf,hfa⟩ := WfDvdMonoid.exists_irreducible_factor hu.1 ha
      exact ⟨f,hf,hab.symm ▸ dvd_mul_of_dvd_left hfa b, (natDegree_le_of_dvd hfa ha).trans ha'⟩
    · obtain ⟨f,hf,hfb⟩ := WfDvdMonoid.exists_irreducible_factor hu.2 hb'
      exact ⟨f,hf,hab.symm ▸ dvd_mul_of_dvd_right hfb a,
        (natDegree_le_of_dvd hfb hb').trans (by omega)⟩
  obtain ⟨f,hf,hfp,hfl⟩ := have_small
  rw [← cp, ← ch, ← ci, ← code_X, ← code_one] at ht
  exact frob_ok hd hd' hp hh hi' hf hfp (k := 0) (by omega) (by rw [natDegree_X]; omega)
    (by simp) (by simp [CharTwo.add_self_eq_zero]) (by have := hf.natDegree_pos; omega) ht

