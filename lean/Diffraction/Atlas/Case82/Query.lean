import Diffraction.Atlas.Case82.Blocks

/-!
# Comparing all candidates at one step of the column search

At lag five the key is the product of two columns. For lag four and
lag three the outer columns are fixed, and the key depends linearly on
the next two columns. Each step retains all pairs with equal keys.
-/

set_option autoImplicit false
namespace Diffraction.Atlas.Case82
open Finset

inductive Key where
  | product
  | linear (a b c : ℕ)

namespace Key

def eval : Key → Duo → ℕ
  | product,p => p.a*p.b
  | linear a b c,p => a*p.a+b*p.b+c

def Safe (k : Key) : Prop := ∀ p : Duo, p.Small → k.eval p < H

theorem product_safe : product.Safe := by
  rintro ⟨a,b⟩ ⟨ha,hb⟩
  exact (Nat.mul_le_mul ha.le hb.le).trans_lt (show 4096*4096 < H by decide)

theorem linear_safe {a b c : ℕ} (ha : a < 4096) (hb : b < 4096) (hc : c ≤ 4096*4096) :
    (linear a b c).Safe := by
  intro p hp
  exact (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul ha.le hp.1.le)
    (Nat.mul_le_mul hb.le hp.2.le)) hc).trans_lt
    (show 4096*4096+4096*4096+4096*4096 < H by decide)

end Key

def write (s : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => write s f n + (f n <<< (32*(s*n)))

theorem write_eq (s n : ℕ) (f : ℕ → ℕ) : write s f n = vec s n f := by
  induction n with
  | zero => rw [write,vec_zero]
  | succ n ih => rw [write,vec_succ,ih,Nat.shiftLeft_eq,Nat.mul_comm (f n)]

def ones (s n : ℕ) := write s (fun _ => 1) n

def column (s n a : ℕ) := if s == 1 then a else write s (read32 a) n

theorem column_eq {n a : ℕ} (s : ℕ) (h : ValidColumn n a) :
    column s n a = vec s n (read32 a) := by
  unfold column
  split
  · next t => exact (beq_iff_eq.mp t).symm ▸ h.2
  exact write_eq _ _ _

def keys (s : ℕ) (z : Batch) : Key → ℕ
  | .product => write s (fun i => Key.product.eval (z.get i)) z.n
  | .linear a b c => a * column s z.n z.a + b * column s z.n z.b + c * ones s z.n

theorem keys_eq {z : Batch} (hz : z.Valid) (k : Key) (s : ℕ) :
    keys s z k = vec s z.n (fun i => k.eval (z.get i)) := by
  cases k with
  | product => exact write_eq _ _ _
  | linear a b c =>
    rw [keys,column_eq s hz.left,column_eq s hz.right,ones,write_eq]
    simp only [vec,pack,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [Key.eval,Batch.get]
    ring

def query (l r : List Batch) (k t : Key) (accept : Duo → Duo → Bool) : Bool :=
  l.all fun x => r.all fun y =>
    compare64 (ones 1 x.n) (ones 64 y.n) (keys 1 x k) (keys 64 y t)
      (fun i j => accept (x.get i) (y.get j))

theorem query_ok {k t : Key} {l r : List Batch} {accept : Duo → Duo → Bool}
    {a b : Duo} (hl : ∀ z ∈ l,z.Valid) (hr : ∀ z ∈ r,z.Valid)
    (hk : k.Safe) (ht : t.Safe)
    (h : query l r k t accept = true)
    (ha : Finds l a) (hb : Finds r b) (e : k.eval a = t.eval b) :
    accept a b = true := by
  obtain ⟨x,hx,i,hi,rfl⟩ := ha
  obtain ⟨y,hy,j,hj,rfl⟩ := hb
  have h1 := hl x hx
  have h2 := hr y hy
  have hh := List.all_eq_true.mp (List.all_eq_true.mp h x hx) y hy
  rw [keys_eq h1,keys_eq h2,ones,ones,write_eq,write_eq] at hh
  exact compare64_ok h1.size h2.size (fun _ he => hk _ (h1.small he))
    (fun _ he => ht _ (h2.small he)) hh hi hj e

end Diffraction.Atlas.Case82

