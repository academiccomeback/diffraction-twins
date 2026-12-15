import Diffraction.Atlas.Case82.Lanes

/-!
# Groups of candidate slice pairs

An x slice has twelve sites. A group stores two parallel vectors of
such slices in 32-bit digits. Both the encoder and the projection back
to individual candidates are checked here.
-/

set_option autoImplicit false
namespace Diffraction.Atlas.Case82
open Finset

/-- Local y,z coordinates are ordered with y changing fastest. -/
structure Duo where
  a : ℕ
  b : ℕ
  deriving DecidableEq

def Duo.Small (p : Duo) := p.a < 4096 ∧ p.b < 4096

def read32 (x i : ℕ) := (x >>> (32*i)) &&& 4294967295

theorem read32_eq (x i : ℕ) : read32 x i = x / 2^(32*i) % 2^32 := by
  rw [read32,Nat.shiftRight_eq_div_pow,show 4294967295=2^32-1 by decide,
    Nat.and_two_pow_sub_one_eq_mod]

theorem vec_zero (s : ℕ) (f : ℕ → ℕ) : vec s 0 f = 0 := by simp [vec,pack]

theorem vec_succ (s n : ℕ) (f : ℕ → ℕ) :
    vec s (n+1) f = vec s n f + 2^(32*(s*n))*f n := by rw [vec,vec,pack,pack,sum_range_succ]

theorem vec_congr {s n : ℕ} {f g : ℕ → ℕ} (he : ∀ i < n, f i = g i) :
    vec s n f = vec s n g := by
  unfold vec pack
  refine sum_congr rfl fun i h => ?_
  rw [he i (mem_range.mp h)]

theorem read32_head {x a : ℕ} (ha : a < 4096) : read32 (x*2^32 + a) 0 = a := by
  rw [read32_eq,Nat.mul_zero,pow_zero,Nat.div_one,Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt (by omega)]

theorem read32_tail {x a i : ℕ} (ha : a < 4096) :
    read32 (x*2^32 + a) (i+1) = read32 x i := by
  rw [read32_eq,read32_eq,show 32*(i+1)=32+32*i by omega,pow_add,
    ← Nat.div_div_eq_div_mul,Nat.mul_comm x,Nat.mul_add_div (by decide),Nat.div_eq_of_lt (show a < 2^32 by omega),Nat.add_zero]

def ValidColumn (n x : ℕ) := (∀ i < n, read32 x i < 4096) ∧ x = vec 1 n (read32 x)

theorem empty_valid : ValidColumn 0 0 := by simp [ValidColumn,vec_zero]

theorem cons_valid {n x a : ℕ} (h : ValidColumn n x) (ha : a < 4096) :
    ValidColumn (n+1) (x*2^32 + a) := by
  constructor
  · intro i hi
    cases i with
    | zero => rwa [read32_head ha]
    | succ i => rw [read32_tail ha]; exact h.1 _ (by omega)
  rw [vec,pack,sum_range_succ',read32_head ha]
  have e := congrArg (fun z : ℕ => z*2^32+a) h.2
  simp only [vec,pack,one_mul,sum_mul] at e
  simp only [one_mul,read32_tail ha,Nat.mul_zero,pow_zero]
  refine e.trans ?_
  apply congrArg (· + a)
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.mul_add,Nat.mul_one,pow_add,Nat.mul_right_comm]

structure Batch where
  n : ℕ
  a : ℕ
  b : ℕ
  deriving DecidableEq

namespace Batch

def get (z : Batch) (i : ℕ) : Duo := ⟨read32 z.a i, read32 z.b i⟩
def empty : Batch := ⟨0,0,0⟩
def push (p : Duo) (z : Batch) : Batch :=
  ⟨z.n+1,z.a*2^32+p.a,z.b*2^32+p.b⟩

structure Valid (z : Batch) : Prop where
  size : z.n ≤ 64
  left : ValidColumn z.n z.a
  right : ValidColumn z.n z.b

theorem valid_empty : empty.Valid := ⟨by decide,empty_valid,empty_valid⟩

theorem Valid.push {z : Batch} {p : Duo} (h : z.Valid) (l : z.n < 64) (e : p.Small) :
    (Batch.push p z).Valid := ⟨l,cons_valid h.left e.1,cons_valid h.right e.2⟩

theorem get_zero {p : Duo} (z : Batch) (h : p.Small) : (push p z).get 0 = p := by
  simp only [get,push,read32_head h.1,read32_head h.2]

theorem get_succ {p : Duo} (z : Batch) (h : p.Small) (i : ℕ) :
    (push p z).get (i+1) = z.get i := by
  simp only [get,push,read32_tail h.1,read32_tail h.2]

theorem Valid.small {z : Batch} (h : z.Valid) {i} (hi : i < z.n) : (z.get i).Small :=
  ⟨h.left.1 i hi,h.right.1 i hi⟩

end Batch

/-- Group a list in the reverse direction so adding at the beginning
only touches a single group. -/
def prepend (p : Duo) : List Batch → List Batch
  | [] => [Batch.push p Batch.empty]
  | z::l =>
    if z.n < 64 then Batch.push p z :: l
    else Batch.push p Batch.empty :: z :: l

def bundle : List Duo → List Batch
  | [] => []
  | p::ps => prepend p (bundle ps)

def Finds (zs : List Batch) (p : Duo) := ∃ z ∈ zs, ∃ i < z.n, z.get i = p

theorem bundle_sound {ps : List Duo} (h : ∀ p ∈ ps, p.Small) :
    (∀ z ∈ bundle ps, z.Valid) ∧ (∀ p ∈ ps, Finds (bundle ps) p) := by
  induction ps with
  | nil => simp [bundle]
  | cons q ps ih =>
    have hq := h q (by simp)
    obtain ⟨hv,hf⟩ := ih (fun p hp => h p (by simp [hp]))
    have h0 := Batch.valid_empty.push (by decide) hq
    rw [bundle]
    cases e : bundle ps with
    | nil =>
      rw [prepend]
      constructor
      · simpa using h0
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨Batch.push _ Batch.empty,by simp,0,by simp [Batch.push],Batch.get_zero _ hq⟩
      obtain ⟨z,hz,_⟩ := hf p hp
      simp [e] at hz
    | cons z zs =>
      rw [e] at hv hf
      rw [prepend]
      split
      next hlt =>
        constructor
        · exact List.forall_mem_cons.mpr ⟨(hv z (by simp)).push hlt hq,
            fun u hu => hv _ (by simp [hu])⟩
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨Batch.push _ z,by simp,0,by simp [Batch.push],Batch.get_zero z hq⟩
        obtain ⟨u,hu,i,hi,rfl⟩ := hf p hp
        rcases List.mem_cons.mp hu with rfl | hu
        · exact ⟨_,by simp,i+1,Nat.succ_lt_succ hi,Batch.get_succ _ hq i⟩
        exact ⟨_,by simp [hu],i,hi,rfl⟩
      next =>
        constructor
        · exact List.forall_mem_cons.mpr ⟨h0,hv⟩
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨Batch.push _ Batch.empty,by simp,0,by simp [Batch.push],Batch.get_zero _ hq⟩
        obtain ⟨u,hu,i,hi,rfl⟩ := hf p hp
        exact ⟨u,List.mem_cons_of_mem _ hu,i,hi,rfl⟩

end Diffraction.Atlas.Case82

