import Diffraction.Margin.Bounds
import Diffraction.Returns.Sites
import Diffraction.Returns.Classification
import Diffraction.General.Fourier

set_option autoImplicit false
noncomputable section
namespace Diffraction.Margin
open Returns General AddMonoidAlgebra Finset
open scoped Pointwise


/-! The checked integer comparisons bound the actual RMS metric.
The two audit paths for the metric are orthogonality on the optical grid
and the digit expansion of the full integer product. -/

variable {S T : Pattern} {r m : ℕ} {a b : Candidate}

def signalOf (a : Candidate) := gridIntensity 6 9 (object a)
def cost (a b : Candidate) := distSq (imageOf a) (imageOf b)

theorem rms_cost (ha : a ∈ labels r) (hb : b ∈ labels r) :
    rms (signalOf a) (signalOf b) ^ 2 = (cost a b : ℝ) := by
  have p := legal_image ha
  have q := legal_image hb
  rw [rms_sq,signalOf,signalOf,object,object,
    grid_parseval (by decide) (by decide) (sheet_support p) (sheet_support q),histogram_energy p q]
  rfl

def distinct (a b : Candidate) := a ≠ b ∧ (a.2 ≠ ∅ ∨ b.2 ≠ ∅)

def role (m : ℕ) (a b : Candidate) :=
  if m = 2 then a.1 ≠ b.1 else a.1 = decide (m=1) ∧ b.1 = decide (m=1)

def compareAt (r m : ℕ) (a b : Candidate) :=
  a ∈ labels r ∧ b ∈ labels r ∧ distinct a b ∧ role m a b

theorem extend_radius {s : ℕ} (hrs : r ≤ s) (h : a ∈ labels r) : a ∈ labels s :=
  label_iff.mpr ⟨(label_iff.mp h).1,(label_iff.mp h).2.trans hrs⟩

theorem different (hr : r ≤ 3) (ha : a ∈ labels r) (hb : b ∈ labels r) (h : distinct a b) :
    number a ≠ number b := by
  intro eq
  have light : sameLight a b := (full_iff (legal_image ha) (legal_image hb)).mpr eq
  rcases identify_three (extend_radius hr ha) (extend_radius hr hb) light with e|e
  · exact h.1 e
  exact h.2.elim (fun x => x e.1) (fun x => x e.2)

theorem bound_from_scheme {d k : ℕ} (hr : r ≤ 3) (hd : d ≤ 14) (hk : k=0 ∨ k=d)
    (scheme : Scheme r m d k) (h : compareAt r m a b) : 2*(d:ℤ) ≤ cost a b := by
  obtain ⟨ha,hb,ne,mode⟩ := h
  have e := different hr ha hb ne
  refine scheme_bound hr hd hk scheme (mem_filter.mpr ⟨ha,?_⟩) (mem_filter.mpr ⟨hb,?_⟩) e
  · by_cases x : m=2
    · exact .inl x
    rw [role,if_neg x] at mode
    exact .inr mode.1
  · by_cases x : m=2
    · exact .inl x
    rw [role,if_neg x] at mode
    exact .inr mode.2

def digit (x j : ℕ) := x / 2^(6*j) % 64

theorem digit_full (hs : Legal S) {i : ℕ} (hi : i < 187) : digit (full S) i = hist S i := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [digit,show (64:ℕ) = 2^6 by decide,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,add_comm]
  by_cases h : t < 6
  · simp [h,bit_full hs hi h]
  have lim : hist S i < 2^t :=
    (small_hist hs i).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (not_lt.mp h))
  simp [h,Nat.testBit_lt_two_pow lim]

def checkCost (a b : Candidate) :=
  ∑ i ∈ range 187, ((digit (number a) i:ℤ) - digit (number b) i)^2

theorem exact_cost (ha : a ∈ labels r) (hb : b ∈ labels r) : cost a b = checkCost a b := by
  unfold cost distSq checkCost diff number
  refine sum_congr rfl fun i hi => ?_
  rw [digit_full (legal_image ha) (mem_range.mp hi),digit_full (legal_image hb) (mem_range.mp hi)]

end Diffraction.Margin
