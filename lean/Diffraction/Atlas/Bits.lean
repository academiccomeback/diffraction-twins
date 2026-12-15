import Diffraction.Atlas.Ops
import Diffraction.Atlas.Mono
import Diffraction.Enumeration.Grid

set_option autoImplicit false
noncomputable section
namespace Diffraction.Atlas
open Finset Routing

open Enumeration Enumeration.Manifest Enumeration.Grid


/-! Logical interpretation of the compressed lookup and bit-union primitives. -/
variable {s : Shape} {m p i j n : ℕ} {f : ℕ → Bool}

theorem every_iff : every f n = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [every]
  | succ n ih =>
    rw [every,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨a,b⟩ i h
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|h
      · exact a
      · exact b i h
    exact fun h => ⟨h n (by omega),fun i hi => h i (by omega)⟩

theorem bit_eq (i : ℕ) : bit i = 2^i := by simp [bit,Nat.shiftLeft_eq]

theorem test_bit (i j : ℕ) : (bit i).testBit j = true ↔ i = j := by
  rw [bit_eq,Nat.testBit_two_pow,decide_eq_true_eq]

theorem row_iff (g : ℕ → ℕ) (n j : ℕ) :
    (row g n).testBit j = true ↔ ∃ i < n, (g i).testBit j = true := by
  induction n with
  | zero => simp [row]
  | succ n ih =>
    rw [row,Nat.testBit_or,Bool.or_eq_true,ih]
    constructor
    · rintro (h|⟨i,hi,h⟩)
      · exact ⟨_,by omega,h⟩
      · exact ⟨_,by omega,h⟩
    rintro ⟨i,hi,h⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|lt
    · exact .inl h
    · exact .inr ⟨i,lt,h⟩

theorem marks_iff : (marks n f).testBit i = true ↔ i < n ∧ f i = true := by
  rw [marks,row_iff]
  constructor
  · rintro ⟨j,hj,h⟩
    split at h
    · obtain rfl := (test_bit j i).mp h; exact ⟨hj,by assumption⟩
    · simp at h
  rintro ⟨a,e⟩
  exact ⟨i,a,by rw [if_pos e,test_bit]⟩

theorem bound (h : ∀ i, m.testBit i = true → i < n) : m < 2^n := by
  have eq : m = m % 2^n := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases e : m.testBit i = true
    · simp [e,h i e]
    · simp [Bool.eq_false_iff.mpr e]
  exact eq.le.trans_lt (Nat.mod_lt _ (by positivity))

theorem marks_small : marks n f < 2^n :=
  bound fun _ h => (marks_iff.mp h).1

theorem small {j : ℕ} (h : m < 2^n) (e : m.testBit j = true) : j < n := by
  by_contra! hi
  rw [Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by decide) hi))] at e
  contradiction

theorem marks_test (h : m < 2^n) : marks n m.testBit = m := by
  apply Nat.eq_of_testBit_eq
  intro i
  exact Bool.eq_iff_iff.mpr (marks_iff.trans ⟨And.right,fun e => ⟨small h e,e⟩⟩)

theorem nz_iff : m ≠ 0 ↔ ∃ i, m.testBit i = true := by
  constructor
  · intro h
    by_contra! none
    exact h (Nat.eq_of_testBit_eq (fun i => by simp [none]))
  · rintro ⟨i,h⟩ rfl
    simp at h

theorem common_bit : (m &&& p) ≠ 0 ↔ ∃ i, m.testBit i = true ∧ p.testBit i = true := by
  simp only [nz_iff,Nat.testBit_and,Bool.and_eq_true]

theorem lit {q : Point Axis} (hq : q ∈ box (dims s)) :
    q ∈ pixels s m ↔ m.testBit (pos s q) = true := by
  rw [mem_pixels,and_iff_right hq]

theorem in_or {q : Point Axis} :
    q ∈ pixels s (m ||| p) ↔ q ∈ pixels s m ∨ q ∈ pixels s p := by
  simp only [mem_pixels,Nat.testBit_or,Bool.or_eq_true,and_or_left]

theorem in_and {q : Point Axis} :
    q ∈ pixels s (m &&& p) ↔ q ∈ pixels s m ∧ q ∈ pixels s p := by
  simp only [mem_pixels,Nat.testBit_and,Bool.and_eq_true]
  tauto

theorem in_xor {q : Point Axis} :
    q ∈ pixels s (m ^^^ p) ↔ (q ∈ pixels s m ∧ q ∉ pixels s p) ∨
      (q ∉ pixels s m ∧ q ∈ pixels s p) := by
  simp only [mem_pixels,Nat.testBit_xor]
  cases m.testBit (pos s q) <;> cases p.testBit (pos s q) <;> simp

theorem pixels_one (h : i < s.volume) : pixels s (bit i) = {voxel s i} := by
  ext q
  rw [mem_pixels,test_bit,mem_singleton]
  constructor
  · rintro ⟨a,rfl⟩
    exact (voxel_pos a).symm
  rintro rfl
  exact ⟨voxel_mem h,(pos_voxel _ _).symm⟩

theorem card_pixels (s : Shape) (m : ℕ) : (pixels s m).card ≤ s.volume :=
  card_image_le.trans ((card_filter_le _ _).trans (card_range _).le)

theorem pixels_inj (a : m < 2^s.volume) (b : p < 2^s.volume) (e : pixels s m = pixels s p) :
    m = p := by rw [← encode_pixels a,e,encode_pixels b]

end Diffraction.Atlas
