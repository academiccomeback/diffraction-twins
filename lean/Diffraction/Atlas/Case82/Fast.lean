import Diffraction.Atlas.Case82.Population

/-!
# Small lookup operations for the x-slice search

The two sixteen-entry tables count and reverse the bits in a nibble.
We verify their three-nibble versions on the complete twelve-bit domain.
-/

set_option autoImplicit false
namespace Diffraction.Atlas.Case82

def nibble (l m : ℕ) := (l >>> (4*(m &&& 15))) &&& 15

def weight (m : ℕ) :=
  let f := nibble 0x4332322132212110
  f m + f (m >>> 4) + f (m >>> 8)

def reverse (m : ℕ) :=
  let f := nibble 0xf7b3d591e6a2c480
  (f m <<< 8) + (f (m >>> 4) <<< 4) + f (m >>> 8)

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private theorem weight_checked : every (fun m => weight m == mass 12 m) 4096 := by
  decide +kernel

private theorem reverse_checked : every (fun m => reverse m == flip m) 4096 := by
  decide +kernel

theorem weight_eq {m : ℕ} (h : m < 4096) : weight m = mass 12 m :=
  beq_iff_eq.mp (every_iff.mp weight_checked m h)

theorem reverse_eq {m : ℕ} (h : m < 4096) : reverse m = flip m :=
  beq_iff_eq.mp (every_iff.mp reverse_checked m h)

theorem fast_signature {p : Six} (hp : p.Small) :
    p.signature reverse = p.signature flip := by
  simp only [Six.signature,Six.word,Six.swap,Duo.swap,reverse_eq hp.1.1,reverse_eq hp.1.2,
    reverse_eq hp.2.1.1,reverse_eq hp.2.1.2,reverse_eq hp.2.2.1,reverse_eq hp.2.2.2]

theorem xor_bound {m n : ℕ} (hm : m < 4096) (hn : n < 4096) : m ^^^ n < 4096 := by
  apply bound (n:=12)
  intro i hi
  rw [Nat.testBit_xor] at hi
  by_contra h
  rw [Bool.eq_false_iff.mpr (mt (Atlas.small (n:=12) hm) h),
    Bool.eq_false_iff.mpr (mt (Atlas.small (n:=12) hn) h)] at hi
  contradiction

def paid (p q : Duo) := weight (p.a ^^^ q.a) + weight (p.b ^^^ q.b)

theorem paid_eq {p q : Duo} (hp : p.Small) (hq : q.Small) : paid p q = cost p q := by
  rw [paid,cost,weight_eq (xor_bound hp.1 hq.1),weight_eq (xor_bound hp.2 hq.2)]

end Diffraction.Atlas.Case82

