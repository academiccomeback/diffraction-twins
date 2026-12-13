import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite count used by the two union bounds. A sorted list of m positions
may contain repeats and a distinguished padding position. High parts are
encoded as a subset by adding the rank. Low parts are stored literally. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Packing
open Finset
variable {m B : ℕ}

abbrev Positions (m B : ℕ) := Fin m → Fin (m*B)

def high (hb : 0 < B) (u : Positions m B) (i : Fin m) : Fin (2*m) :=
  ⟨(u i).val / B + i.val, by
    have r := (Nat.div_lt_iff_lt_mul hb).mpr (u i).isLt
    omega⟩

def low (hb : 0 < B) (u : Positions m B) (i : Fin m) : Fin B :=
  ⟨(u i).val % B, Nat.mod_lt _ hb⟩

theorem high_strict (hb : 0 < B) {u : Positions m B} (h : Monotone u) :
    StrictMono (high hb u) := by
  intro i j lt
  have mon : (u i).val ≤ (u j).val := h lt.le
  have step : (u i).val / B ≤ (u j).val / B := Nat.div_le_div_right mon
  exact show (u i).val / B + i.val < (u j).val / B + j.val from
    Nat.add_lt_add_of_le_of_lt step lt

def pack (hb : 0 < B) (u : Positions m B) :=
  (Set.range (high hb u), low hb u)

theorem unpack (hb : 0 < B) {u v : Positions m B} (hu : Monotone u) (hv : Monotone v)
    (h : pack hb u = pack hb v) : u = v := by
  have heads : Set.range (high hb u) = Set.range (high hb v) := congrArg Prod.fst h
  have tails : low hb u = low hb v := congrArg Prod.snd h
  have exactHigh := (OrderEmbedding.range_eq_iff
    (f:=.ofStrictMono (high hb u) (high_strict hb hu))
    (g:=.ofStrictMono (high hb v) (high_strict hb hv))).mp heads
  funext i
  have hi : high hb u i = high hb v i := DFunLike.congr_fun exactHigh i
  have quot : (u i).val / B = (v i).val / B := Nat.add_right_cancel
    (show (u i).val / B + i.val = (v i).val / B + i.val from congrArg Fin.val hi)
  have rem : (u i).val % B = (v i).val % B := congrArg Fin.val (congrFun tails i)
  apply Fin.ext
  calc
    _ = (u i).val % B + B*((u i).val/B) := (Nat.mod_add_div _ _).symm
    _ = (v i).val % B + B*((v i).val/B) := by rw [quot,rem]
    _ = _ := Nat.mod_add_div _ _

theorem count (b : ℕ) (S : Finset (Positions m (2^b))) (sorted : ∀ p ∈ S, Monotone p) :
    S.card ≤ 2^((b+2)*m) := by
  classical
  have hb : 0 < 2^b := Nat.pow_pos (by decide)
  have h : S.card ≤ (univ : Finset (Set (Fin (2*m)) × (Fin m → Fin (2^b)))).card := by
    apply card_le_card_of_injOn (pack hb) (fun _ _ => mem_univ _)
    exact fun u hu v hv e => unpack hb (sorted u hu) (sorted v hv) e
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_set, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, ← pow_mul, ← pow_add] at h
  rwa [show (b+2)*m = 2*m+b*m by ring]

theorem union_bound {α β : Type*} [DecidableEq β] (bad : α → Finset β)
    (inputs : Finset α) (a b : ℕ) (ca : inputs.card ≤ 2^a)
    (cb : ∀ p ∈ inputs, (bad p).card ≤ 2^b) :
    (inputs.biUnion bad).card ≤ 2^(a+b) := by
  calc
    _ ≤ ∑ x ∈ inputs, (bad x).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ inputs, 2^b := Finset.sum_le_sum cb
    _ = inputs.card * 2^b := by simp
    _ ≤ 2^a * 2^b := Nat.mul_le_mul_right _ ca
    _ = _ := (pow_add _ _ _).symm

theorem horizontal_budget {k : ℕ} (hk : 1 ≤ k) :
    48*(1024*k)+21 < 25*k*2^11 ∧ (11+2)*(25*k)+512*k+187*k = 1024*k ∧
    (11+2)*(25*k)+512*k < 1024*k-2 := by omega

theorem vertical_budget {k : ℕ} (hk : 1 ≤ k) :
    156*(1024*k)+6 < 28*k*2^13 ∧ (13+2)*(28*k)+512*k+92*k = 1024*k ∧
    (13+2)*(28*k)+512*k < 1024*k-2 := by omega

end Diffraction.Packing
