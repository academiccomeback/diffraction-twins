import Diffraction.Enumeration.Jobs

/-! Row-major numbering and carryless convolution. Evaluation in radix
b ≥ 2 separates all binary sections, even when their first nonzero
serialized positions differ. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Enumeration
open Finset MvPolynomial
variable {ι R : Type*} [CommSemiring R] {d u v a z : Index ι}
  {order : List ι} {s : Finset ι}

/-- The first axis listed changes fastest. -/
def serial (d : Index ι) (z : Index ι) : List ι → ℕ
  | [] => 0
  | i :: l => z i + (d i+1) * serial d z l

@[simp] theorem serial_zero (d : Index ι) (l : List ι) : serial d 0 l = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [serial,ih]

theorem serial_add (d y z : Index ι) (l : List ι) :
    serial d (y+z) l = serial d y l + serial d z l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [serial,Finsupp.add_apply,ih]
    ring

theorem serial_lt (hz : z ≤ d) (l : List ι) :
    serial d z l < (l.map fun i => d i+1).prod := by
  induction l with
  | nil => exact Nat.zero_lt_one
  | cons i l ih =>
    simp only [List.map_cons,List.prod_cons,serial]
    have step := Nat.mul_le_mul_left (d i+1) (Nat.succ_le_of_lt ih)
    rw [Nat.mul_succ] at step
    have := hz i
    omega

theorem serial_coordinates {y : Index ι} (hy : y ≤ d) (hz : z ≤ d)
    (e : serial d y order = serial d z order) : ∀ i ∈ order, y i = z i := by
  induction order with
  | nil => simp
  | cons i l ih =>
    simp only [serial] at e
    have digit := congrArg (fun t => t % (d i+1)) e
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hy i)),
      Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hz i))] at digit
    rw [digit] at e
    have rest := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) (Nat.add_left_cancel e)
    intro j hj
    rcases List.mem_cons.mp hj with rfl | h
    · exact digit
    · exact ih rest j h

/-- Multiplying the serialized bit vectors by XOR convolution produces
the coefficient in the original box. No out-of-box pair can alias it. -/
theorem carryless {U V : Poly ι Bit} (split : u + v = d) (hu : Fits u U) (hv : Fits v V)
    (all : ∀ i, i ∈ order) (hz : z ≤ d) :
    coeff z (U*V) =
      ∑ a ∈ U.support, ∑ b ∈ V.support,
        if serial d a order + serial d b order = serial d z order
          then coeff a U * coeff b V else 0 := by
  classical
  conv_lhs =>
    rw [← support_sum_monomial_coeff U,← support_sum_monomial_coeff V,sum_mul,coeff_sum]
  apply sum_congr rfl
  intro a ha
  rw [mul_sum,coeff_sum]
  apply sum_congr rfl
  intro b hb
  have bound : a+b ≤ d := split ▸ add_le_add (hu.bound ha) (hv.bound hb)
  have iff : serial d (a+b) order = serial d z order ↔ a+b = z :=
    ⟨fun e => Finsupp.ext (fun i => serial_coordinates bound hz e i (all i)),congrArg (fun t => serial d t order)⟩
  rw [monomial_mul,coeff_monomial,← serial_add]
  simp only [iff]

def binary (P : Poly ι ℤ) : Prop := ∀ y ∈ P.support, coeff y P = 1

theorem binary_code [Fintype ι] [DecidableEq ι] {A : Routing.Mask ι} {w : Routing.Point ι}
    (h : A ⊆ Routing.box w) : binary (code ℤ A) := by
  intro z hz
  rw [coeff_code ℤ h,if_pos ((code_support h z).mp hz)]

theorem binary_select {P : Poly ι ℤ} (hp : binary P) (f : Index ι → Prop) [DecidablePred f] :
    binary (select f P) := by
  intro z hz
  rw [mem_support_iff,coeff_select] at hz
  rw [coeff_select]
  split
  next h =>
    rw [if_pos h] at hz
    exact hp z (mem_support_iff.mpr hz)
  next h => exact False.elim (hz (if_neg h))

/-- Evaluate the selected axes in the given radix. Unlisted axes have
weight zero in the serial number. -/
def radix (b : ℤ) (d : Index ι) (order : List ι) : Poly ι ℤ →+* ℤ :=
  AddMonoidAlgebra.liftNCRingHom (RingHom.id ℤ)
    { toFun := fun y => b ^ serial d y.toAdd order
      map_one' := by change b ^ serial d 0 order = 1; simp
      map_mul' := by
        intro y z
        change b ^ serial d (y.toAdd + z.toAdd) order = _
        rw [serial_add,pow_add] }
    (fun _ _ => Commute.all _ _)

@[simp] theorem radix_term (b : ℤ) (d : Index ι) (l : List ι) (a : Index ι) (r : ℤ) :
    radix b d l (monomial a r) = r * b ^ serial d a l := by
  rw [← single_eq_monomial,radix,AddMonoidAlgebra.liftNCRingHom_single]
  rfl

variable {b : ℤ} {P Q : Poly ι ℤ}

theorem radix_sum (hp : binary P) (b : ℤ) (d : Index ι) (l : List ι) :
    radix b d l P = ∑ z ∈ P.support, b ^ serial d z l := by
  conv_lhs => rw [← support_sum_monomial_coeff P,map_sum]
  exact sum_congr rfl fun z hz => by rw [radix_term,hp _ hz,one_mul]

theorem radix_positive (hb : 2 ≤ b) (hp : binary P) (ne : P ≠ 0) (d : Index ι) (l : List ι) :
    0 < radix b d l P := by
  rw [radix_sum hp]
  exact sum_pos (fun _ _ => pow_pos (by omega) _) (support_nonempty.mpr ne)

private theorem lower_digits (hb : 2 ≤ b) (n : ℕ) :
    (∑ i ∈ range n, b^i) < b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,pow_succ]
    have h := mul_le_mul_of_nonneg_left hb (pow_pos (by omega : 0 < b) n).le
    linarith

private theorem powers_strict (hb : 2 ≤ b) {S T : Finset ℕ} {k : ℕ}
    (hk : k ∈ S) (ht : ∀ i ∈ T, i < k) :
    (∑ i ∈ T, b^i) < ∑ i ∈ S, b^i := by
  have pos (i : ℕ) : 0 ≤ b^i := (pow_pos (by omega : 0 < b) i).le
  exact lt_of_le_of_lt
    (sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.mpr (ht i hi)) (fun i _ _ => pos i))
    ((lower_digits hb k).trans_le (single_le_sum (fun i _ => pos i) hk))

theorem powers_unique (hb : 2 ≤ b) {S T : Finset ℕ}
    (e : (∑ i ∈ S, b^i) = ∑ i ∈ T, b^i) : S = T := by
  have remove (A B : Finset ℕ) :
      (∑ i ∈ A \ B, b^i) + (∑ i ∈ A ∩ B, b^i) = ∑ i ∈ A, b^i := by
    have eq : A \ (A ∩ B) = A \ B := by ext; simp
    rw [← eq]
    exact sum_sdiff inter_subset_left
  have diff : (∑ i ∈ S \ T, b^i) = ∑ i ∈ T \ S, b^i := by
    rw [← remove S T, ← remove T S, inter_comm T] at e
    exact add_right_cancel e
  rcases ((S \ T) ∪ (T \ S)).eq_empty_or_nonempty with empty | ne
  · have := union_eq_empty.mp empty
    exact Subset.antisymm (sdiff_eq_empty_iff_subset.mp this.1)
      (sdiff_eq_empty_iff_subset.mp this.2)
  let k := ((S \ T) ∪ (T \ S)).max' ne
  rcases mem_union.mp (max'_mem _ ne) with hs | ht
  · have lower (i) (hi : i ∈ T \ S) : i < k := by
      have le : i ≤ k := le_max' _ _ (mem_union_right _ hi)
      exact lt_of_le_of_ne le (fun eq => (mem_sdiff.mp hi).2 (eq.symm ▸ (mem_sdiff.mp hs).1))
    exact False.elim ((powers_strict hb hs lower).ne diff.symm)
  · have lower (i) (hi : i ∈ S \ T) : i < k := by
      have le : i ≤ k := le_max' _ _ (mem_union_left _ hi)
      exact lt_of_le_of_ne le (fun eq => (mem_sdiff.mp hi).2 (eq.symm ▸ (mem_sdiff.mp ht).1))
    exact False.elim ((powers_strict hb ht lower).ne diff)

def Section (s : Finset ι) (a : Index ι) (P : Poly ι ℤ) : Prop :=
  ∀ z ∈ P.support, On s a z

theorem section_slice (P : Poly ι ℤ) (s : Finset ι) (a : Index ι) :
    Section s a (slice s a P) := by
  intro z hz
  rw [mem_support_iff,slice,coeff_select] at hz
  split at hz
  · assumption
  · contradiction

theorem serial_section (all : ∀ i, i ∈ order ∨ i ∈ s)
    {y : Index ι} (hy : y ≤ d) (hz : z ≤ d) (oy : On s a y) (oz : On s a z)
    (e : serial d y order = serial d z order) : y = z := by
  ext i
  rcases all i with hin | hout
  · exact serial_coordinates hy hz e i hin
  · exact (oy i hout).trans (oz i hout).symm

theorem section_injective (hb : 2 ≤ b) (all : ∀ i, i ∈ order ∨ i ∈ s)
    (hp : binary P) (hq : binary Q) (fp : Fits d P) (fq : Fits d Q)
    (sp : Section s a P) (sq : Section s a Q)
    (e : radix b d order P = radix b d order Q) : P = Q := by
  let f := fun y => serial d y order
  have inj {T : Poly ι ℤ} (fit : Fits d T) (sect : Section s a T) :
      Set.InjOn f ↑T.support :=
    fun _ hy _ hz he => serial_section all (fit.bound hy) (fit.bound hz)
      (sect _ hy) (sect _ hz) he
  have same : P.support.image f = Q.support.image f := by
    apply powers_unique hb
    rw [sum_image (inj fp sp),sum_image (inj fq sq)]
    simpa only [radix_sum hp,radix_sum hq] using e
  have support : P.support = Q.support := by
    ext z
    constructor
    · intro hz
      obtain ⟨y,hy,eq⟩ := mem_image.mp (same ▸ mem_image_of_mem f hz : f z ∈ Q.support.image f)
      exact serial_section all (fq.bound hy) (fp.bound hz) (sq _ hy) (sp _ hz) eq ▸ hy
    · intro hz
      obtain ⟨y,hy,eq⟩ := mem_image.mp (same.symm ▸ mem_image_of_mem f hz : f z ∈ P.support.image f)
      exact serial_section all (fp.bound hy) (fq.bound hz) (sp _ hy) (sq _ hz) eq ▸ hy
  apply MvPolynomial.ext
  intro z
  by_cases hz : z ∈ P.support
  · rw [hp _ hz,hq _ (support ▸ hz)]
  · rw [notMem_support_iff.mp hz,notMem_support_iff.mp (show z ∉ Q.support by rwa [← support])]

end Diffraction.Enumeration
