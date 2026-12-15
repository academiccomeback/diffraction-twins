import Diffraction.Enumeration.TermsProof
import Diffraction.Enumeration.CounterProof

/-! The bit-sliced convolution agrees at every known output with the
corresponding binary mask. Unknown outputs carry no assertions. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Enumeration.Matrix
open Manifest MvPolynomial Routing Grid

variable {s : Shape} {u v : Index Axis} {U V : Poly Axis Bit} {f : Table}
  {r i j a b c : ℕ} {back : Bool} {A B : Routing.Mask Axis}

def digit (a : Bool) : Bit := if a then 1 else 0

theorem digit_xor (a b : Bool) : digit (a ^^ b) = digit a + digit b := by
  cases a <;> cases b <;> decide

theorem digit_and (a b : Bool) : digit (a && b) = digit a * digit b := by
  cases a <;> cases b <;> decide

@[simp] theorem digit_read (x : Bit) : digit (decide (x ≠ 0)) = x := by
  by_cases h : x = 0
  · simp [h,digit]
  · simp [digit,bit_one h]

def witness (u v : Index Axis) (U V : Poly Axis Bit) : Assignment := fun k =>
  if k < (lengths u).volume then decide (coeff (stamp (lengths u) k) U ≠ 0)
  else decide (coeff (stamp (lengths v) (k - (lengths u).volume)) V ≠ 0)

theorem witness_first (hi : i < (lengths u).volume) :
    digit (witness u v U V i) = coeff (stamp (lengths u) i) U := by
  rw [witness,if_pos hi,digit_read]

/-- Only the degree bounds and electrode equation are needed for the
packed drawing operations. In particular padded boxes are permitted. -/
structure Inputs (u v : Index Axis) (U V : Poly Axis Bit) : Prop where
  fitU : Fits u U
  fitV : Fits v V
  face : front 0 V = front 0 (rev v V)

namespace Inputs

theorem last (h : Inputs u v U V) (a : Index Axis)
    (ha : a ≤ v) (last : a 0 = v 0) : coeff a V = coeff (v-a) V := by
  have zero : (v-a) 0 = 0 := by rw [Finsupp.tsub_apply,last,Nat.sub_self]
  have eq := first_reverse h.fitV h.face (v-a) (sub_bound v a) zero
  rw [twice_sub ha] at eq
  exact eq.symm

theorem witness_second (h : Inputs u v U V) (hj : j < (lengths v).volume) :
    digit (witness u v U V (second (lengths u) (lengths v) j)) =
    coeff (stamp (lengths v) j) V := by
  unfold second
  rw [witness,if_neg (by omega),Nat.add_sub_cancel_left,digit_read]
  split
  · next eq =>
    rw [stamp_flip hj]
    apply (h.last _ (stamp_bound hj) _).symm
    rw [beq_iff_eq] at eq
    simp only [stamp,tag_x,locate,lengths]
    simp only [lengths] at eq
    omega
  · rfl

end Inputs

def chooseRev (v : Index Axis) (V : Poly Axis Bit) (back : Bool) :=
  if back then rev v V else V

namespace Inputs

theorem witness_back (h : Inputs u v U V) (hj : j < (lengths v).volume) :
    digit (witness u v U V (second (lengths u) (lengths v)
      (if back then flip (lengths v) j else j))) =
    coeff (stamp (lengths v) j) (chooseRev v V back) := by
  cases back
  · exact witness_second h hj
  · simp only [chooseRev,↓reduceIte]
    rw [witness_second h (flip_lt hj),stamp_flip hj,coeff_rev h.fitV (stamp_bound hj)]

end Inputs

@[simp] theorem byKey_eq (cols : Cols) (k : ℕ) : byKey cols k = lookup cols k := by
  cases k <;> rfl

@[simp] theorem peek_eq (xs : Image) (k : ℕ) : peek xs k = xs[k]?.join := by
  cases k <;> rfl

namespace Inputs

theorem dot_digit (h : Inputs u v U V)
    (row : Row f (witness u v U V) r) (ts : Terms)
    (bounds : ∀ t ∈ ts, t.1 < (lengths u).volume ∧ t.2 < (lengths v).volume)
    (known : dot f.cols (lengths u) (lengths v) back ts = some c) :
    digit (c.testBit r) = (ts.map (fun t => coeff (stamp (lengths u) t.1) U *
      coeff (stamp (lengths v) t.2) (chooseRev v V back))).sum := by
  induction ts generalizing c with
  | nil =>
    simp only [dot,Option.some.injEq] at known
    simp [← known,digit]
  | cons p ts ih =>
    obtain ⟨i,j⟩ := p
    obtain ⟨hi,hj⟩ := bounds _ List.mem_cons_self
    rw [dot] at known
    split at known
    · contradiction
    · next a ea =>
      split at known
      · contradiction
      · next b eb =>
        split at known
        · contradiction
        · next x ex =>
          rw [byKey_eq] at ea eb
          rw [← Option.some.inj known,Nat.testBit_xor,Nat.testBit_and,digit_xor,digit_and,
            row.read ea,row.read eb,witness_first hi,witness_back h hj,
            ih (fun t ht => bounds t (List.mem_cons_of_mem _ ht)) ex,List.map_cons,List.sum_cons]

theorem draw_digit (h : Inputs u v U V)
    (row : Row f (witness u v U V) r) (hi : i < s.volume)
    (known : peek (draw f (lengths u) (lengths v) back
      (polynomials s (lengths u) (lengths v))) i = some c) :
    digit (c.testBit r) = coeff (stamp s i) (U * chooseRev v V back) := by
  simp only [peek_eq,draw,polynomials,List.getElem?_map,List.getElem?_range hi,
    Option.map_some,Option.join_some] at known
  rw [dot_digit h row _ _ known]
  · apply terms_sum h.fitU
    cases back
    · exact h.fitV
    · exact fits_rev _ _
  · rintro ⟨a,b⟩ ht
    obtain ⟨ha,hb,-⟩ := terms_iff.mp ht
    exact ⟨ha,hb⟩

end Inputs

/-- Interpret every known pixel in a partial packed output. -/
def Shows (s : Shape) (r : ℕ) (xs : Image) (A : Routing.Mask Axis) : Prop :=
  ∀ ⦃i c : ℕ⦄, i < s.volume → peek xs i = some c →
    (c.testBit r = true ↔ voxel s i ∈ A)

namespace Inputs

theorem draw_shows (h : Inputs u v U V)
    (row : Row f (witness u v U V) r)
    (ha : A ⊆ box (dims s)) (prod : code Bit A = U * chooseRev v V back) :
    Shows s r (draw f (lengths u) (lengths v) back
      (polynomials s (lengths u) (lengths v))) A := by
  intro i c hi known
  have eq := draw_digit h row hi known
  rw [← prod,stamp_eq,coeff_code Bit ha,site_index (voxel_mem hi),digit] at eq
  by_cases t : voxel s i ∈ A <;> simp [t] at eq ⊢ <;> assumption

theorem draw_pair (h : Inputs u v U V)
    (row : Row f (witness u v U V) r) (ha : A ⊆ box (dims s)) (hb : B ⊆ box (dims s))
    (p : Factors (cap (dims s)) (code Bit A) (code Bit B) u v U V) :
    let t := polynomials s (lengths u) (lengths v)
    Shows s r (draw f (lengths u) (lengths v) false t) A ∧
      Shows s r (draw f (lengths u) (lengths v) true t) B :=
  ⟨draw_shows h row ha p.first,draw_shows h row hb p.second⟩

end Inputs

theorem witness_second (h : Restrictions 0 u v U V) (hj : j < (lengths v).volume) :
    digit (witness u v U V (second (lengths u) (lengths v) j)) =
    coeff (stamp (lengths v) j) V :=
  Inputs.witness_second ⟨h.fitU,h.fitV,h.face⟩ hj

theorem draw_pair (h : Restrictions 0 u v U V)
    (row : Row f (witness u v U V) r) (ha : A ⊆ box (dims s)) (hb : B ⊆ box (dims s))
    (p : Factors (cap (dims s)) (code Bit A) (code Bit B) u v U V) :
    let t := polynomials s (lengths u) (lengths v)
    Shows s r (draw f (lengths u) (lengths v) false t) A ∧
      Shows s r (draw f (lengths u) (lengths v) true t) B :=
  Inputs.draw_pair ⟨h.fitU,h.fitV,h.face⟩ row ha hb p

end Diffraction.Enumeration.Matrix
