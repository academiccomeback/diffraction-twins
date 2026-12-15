import Diffraction.Atlas.Bits

/-!
# Exact parallel comparisons of small integers

The return search needs large families of comparisons between two lists of
nonnegative integer signatures. Each comparison receives its own 32-bit
digit. For integers x,y below H = 2³¹, both H+x−y and H+x−y−1 lie
within one digit. Their high bits differ when x=y. Sums and products here
are natural-number operations. The proof checks the digit bounds and
ensures that every equality reaches the continuation of the search.
-/

set_option autoImplicit false
namespace Diffraction.Atlas.Case82
open Finset

def H : ℕ := 2^31

def atTopBit (k : ℕ) := 32*k+31

def pack {ι : Type} (s : Finset ι) (pos f : ι → ℕ) :=
  ∑ i ∈ s, 2^(32*pos i)*f i

private theorem pack_digits {ι : Type} (f pos : ι → ℕ) (n : ℕ) (s : Finset ι)
    (hi : Set.InjOn pos ↑s)
    (hb : ∀ i ∈ s, pos i < n)
    (hf : ∀ i ∈ s, f i < 2^32) :
    pack s pos f < 2^(32*n) ∧
    ∀ i ∈ s, (pack s pos f).testBit (atTopBit (pos i)) = (f i).testBit 31 := by
  classical
  induction n generalizing s with
  | zero =>
    have h : s = ∅ := eq_empty_iff_forall_notMem.mpr fun i he => by have := hb i he; omega
    simp [h,pack]
  | succ n ih =>
    by_cases he : ∃ a ∈ s, pos a = n
    · obtain ⟨a,ha,ea⟩ := he
      have sub := erase_subset a s
      have b : ∀ i ∈ s.erase a, pos i < n := by
        intro i h
        obtain ⟨ne,hm⟩ := mem_erase.mp h
        have e : pos i ≠ n := fun hi' => ne (hi hm ha (hi'.trans ea.symm))
        have := hb i hm
        omega
      obtain ⟨lt,r⟩ := ih (s.erase a) (hi.mono sub) b (fun i h => hf i (sub h))
      have e : pack s pos f = 2^(32*n)*f a + pack (s.erase a) pos f := by
        rw [pack,pack,← add_sum_erase _ _ ha,ea]
      rw [e]
      constructor
      · rw [Nat.mul_add,Nat.mul_one,pow_add]
        have := Nat.mul_le_mul_left (2^(32*n)) (show f a+1 ≤ 2^32 from hf a ha)
        rw [Nat.mul_add,Nat.mul_one] at this
        omega
      intro i h
      rw [Nat.two_pow_add_eq_or_of_lt lt,Nat.testBit_or,Nat.testBit_two_pow_mul]
      by_cases eq : i = a
      · subst i
        have ht : (pack (s.erase a) pos f).testBit (32*n+31) = false :=
          Nat.testBit_lt_two_pow (lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
        simp only [ea,atTopBit,ht,Nat.add_sub_cancel_left,decide_eq_true (show 32*n+31 ≥ 32*n by omega),
          Bool.true_and,Bool.or_false]
      have hm := mem_erase.mpr ⟨eq,h⟩
      have hlt : ¬atTopBit (pos i) ≥ 32*n := by have := b i hm; unfold atTopBit; omega
      rw [r i hm,decide_eq_false hlt,Bool.false_and,Bool.false_or]
    have b : ∀ i ∈ s, pos i < n := by
      intro i h
      have e : pos i ≠ n := fun e => he ⟨i,h,e⟩
      have := hb i h
      omega
    obtain ⟨lt,r⟩ := ih s hi b hf
    exact ⟨lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega)),r⟩

def flags (ones left right : ℕ) : ℕ :=
  let high := ones <<< 31
  let delta := high+left-right
  (delta ^^^ (delta-ones)) &&& high

theorem marked {ι : Type} {s : Finset ι} {pos : ι → ℕ}
    (hi : Set.InjOn pos ↑s) (n : ℕ) (hb : ∀ i ∈ s, pos i < n) {f g : ι → ℕ}
    (hf : ∀ i ∈ s, f i < H) (hg : ∀ i ∈ s, g i < H)
    {a : ι} (ha : a ∈ s) (e : f a = g a) :
    (flags (pack s pos (fun _ => 1)) (pack s pos f) (pack s pos g)).testBit
      (atTopBit (pos a)) = true := by
  let d := fun i => H+f i-g i
  have hhigh : (pack s pos (fun _ => 1) <<< 31) = pack s pos (fun _ => H) := by
    simp only [Nat.shiftLeft_eq,H,pack,sum_mul,mul_one]
  have hd (i : ι) (h : i ∈ s) : 0 < d i ∧ d i < 2^32 := by
    have := hf i h
    have := hg i h
    unfold d H at *
    omega
  have h1 : pack s pos (fun _ => H) + pack s pos f - pack s pos g = pack s pos d := by
    apply Nat.sub_eq_of_eq_add
    simp only [pack,← sum_add_distrib]
    apply sum_congr rfl
    intro i h
    have hle : g i ≤ H+f i := (hg i h).le.trans (Nat.le_add_right _ _)
    rw [← Nat.mul_add,← Nat.mul_add,show d i+g i=H+f i from Nat.sub_add_cancel hle]
  have h2 : pack s pos d - pack s pos (fun _ => 1) = pack s pos (fun i => d i-1) := by
    apply Nat.sub_eq_of_eq_add
    simp only [pack,← sum_add_distrib]
    apply sum_congr rfl
    intro i h
    rw [← Nat.mul_add,Nat.sub_add_cancel (hd i h).1]
  have bc := (pack_digits (fun _ => H) _ n s hi hb (fun _ _ => by decide)).2 a ha
  have bd := (pack_digits d _ n s hi hb (fun i h => (hd i h).2)).2 a ha
  have be := (pack_digits (fun i => d i-1) _ n s hi hb
    (fun i h => (Nat.sub_le _ _).trans_lt (hd i h).2)).2 a ha
  have de : d a = H := by simp [d,e]
  simp only [flags,hhigh,h1,h2,Nat.testBit_and,Nat.testBit_xor,bc,bd,be,de]
  decide

/-- Split at powers of two, looking for a nonzero high half. Each
candidate bit is bit 31 of its digit. Correctness of the search only
depends on the final word being empty after all checked bits are removed. -/
def locate : ℕ → ℕ → ℕ
  | 0, _ => 31
  | n+1,w =>
    let step := 32 <<< n
    let hi := w >>> step
    if hi == 0 then locate n w else step + locate n hi

/-- Check only the set bits of a comparison word. A shortage of fuel
is a failed check, so no truncation assumption enters the proof. -/
def sweep (p : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, w => w == 0
  | n+1,w =>
    if w == 0 then true else
    let i := locate 12 w
    p (i/32) && sweep p n (w ^^^ (1 <<< i))

theorem sweep_ok {p : ℕ → Bool} {w k n : ℕ} (h : sweep p n w = true)
    (e : w.testBit (atTopBit k) = true) : p k = true := by
  induction n generalizing w with
  | zero =>
    simp only [sweep,beq_iff_eq] at h
    simp [h] at e
  | succ n ih =>
    rw [sweep] at h
    split at h
    next t =>
      rw [beq_iff_eq] at t
      simp [t] at e
    next =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨a,b⟩ := h
      by_cases hi : locate 12 w = atTopBit k
      · rwa [hi,show atTopBit k/32=k by unfold atTopBit; omega] at a
      apply ih b
      rw [Nat.testBit_xor,e,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow]
      simp [hi]

/-- A group of at most 64 signatures on each side. The dense left
vector uses stride one. The sparse right vector uses stride 64. -/
def compare64 (ox oy x y : ℕ) (p : ℕ → ℕ → Bool) : Bool :=
  sweep (fun k => p (k%64) (k/64)) 4096 (flags (ox*oy) (x*oy) (ox*y))

def vec (stride n : ℕ) (f : ℕ → ℕ) := pack (range n) (fun i => stride*i) f

def ix (z : ℕ × ℕ) := z.1 + 64*z.2

theorem cartesian (m n : ℕ) (f g : ℕ → ℕ) :
    vec 1 m f * vec 64 n g =
      pack (range m ×ˢ range n) ix (fun z => f z.1 * g z.2) := by
  simp only [vec,pack,sum_product,sum_mul_sum,ix,one_mul,Nat.mul_add,pow_add]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem compare64_ok {p : ℕ → ℕ → Bool} {m n i j : ℕ} {f g : ℕ → ℕ}
    (hm : m ≤ 64) (hn : n ≤ 64) (hf : ∀ i < m, f i < H) (hg : ∀ j < n, g j < H)
    (h : compare64 (vec 1 m (fun _ => 1)) (vec 64 n (fun _ => 1))
      (vec 1 m f) (vec 64 n g) p = true)
    (hi : i < m) (hj : j < n) (e : f i = g j) : p i j = true := by
  let s := range m ×ˢ range n
  have inj : Set.InjOn ix ↑s := by
    rintro ⟨a,b⟩ ha ⟨c,d⟩ hc he
    simp only [s,mem_coe,mem_product,mem_range,ix] at *
    exact Prod.ext (by omega) (by omega)
  have bound (z : ℕ × ℕ) (hz : z ∈ s) : ix z < 4096 := by
    simp only [s,mem_product,mem_range] at hz
    unfold ix
    omega
  have hm' (z : ℕ × ℕ) (hz : z ∈ s) := hf z.1 (mem_range.mp (mem_product.mp hz).1)
  have hn' (z : ℕ × ℕ) (hz : z ∈ s) := hg z.2 (mem_range.mp (mem_product.mp hz).2)
  have hit := marked inj 4096 bound (f := fun z => f z.1) (g := fun z => g z.2) hm' hn'
    (a := (i,j)) (mem_product.mpr ⟨mem_range.mpr hi,mem_range.mpr hj⟩) e
  simp only [compare64,cartesian,one_mul,mul_one] at h
  have ht := sweep_ok h hit
  change p ((i+64*j)%64) ((i+64*j)/64) = true at ht
  rwa [show (i+64*j)%64=i by omega,show (i+64*j)/64=j by omega] at ht

end Diffraction.Atlas.Case82

