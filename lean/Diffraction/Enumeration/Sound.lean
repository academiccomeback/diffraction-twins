import Diffraction.Enumeration.Evaluate
import Diffraction.Enumeration.FrontProof
import Diffraction.Enumeration.LagProof
import Diffraction.Enumeration.PackedGraph

/-! Soundness of scheduled evaluations. A successful check can only
exclude assignments without the required pair, or return actual table
membership. This holds even if a schedule omits a test altogether. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Enumeration.Matrix
open Manifest Routing Grid

structure Instance (s : Shape) (A B : Routing.Mask Axis)
    (u v : Index Axis) (U V : Poly Axis ℤ) : Prop where
  robust : Robust 0 (dims s) A B
  signed : Factors (cap (dims s)) (code ℤ A) (code ℤ B) u v U V
  binary : Factors (cap (dims s)) (code Bit A) (code Bit B) u v (parity U) (parity V)
  restrictions : Restrictions 0 u v (parity U) (parity V)

variable {s : Shape} {A B : Routing.Mask Axis} {u v : Index Axis}
  {U V : Poly Axis ℤ} {f : Table} {r base n j : ℕ}

abbrev bits (u v : Index Axis) (U V : Poly Axis ℤ) := witness u v (parity U) (parity V)

def Listed (s : Shape) (A B : Routing.Mask Axis) : Prop :=
  (encode s A,encode s B) ∈ Atlas.atlas s

theorem Instance.step (h : Instance s A B u v U V) (repr : Represents f (bits u v U V))
    (st : Step) :
    Represents (estimate s (lengths u) (lengths v)
      (polynomials s (lengths u) (lengths v)) st f) (bits u v U V) := by
  obtain ⟨i,row⟩ := repr
  have ok := h.robust
  let t := polynomials s (lengths u) (lengths v)
  let a := draw f (lengths u) (lengths v) false t
  let b := draw f (lengths u) (lengths v) true t
  obtain ⟨ha,hb⟩ : Shows s i a A ∧ Shows s i b B :=
    draw_pair h.restrictions row ok.insideA ok.insideB h.binary
  let c := if st.flags.testBit 0 then f.live &&& frontiers f (lengths u) (lengths v) else f.live
  let d := if st.flags.testBit 1 then c &&& orientation f (lengths u) (lengths v) else c
  let l := if st.flags.testBit 2 then d &&& seams s a f.live else d
  let m := if st.flags.testBit 3 then l &&& blanks s b f.live else l
  let g := drop { f with live := m } (lags s (lengths u) (lengths v) a b st.bits st.checks)
  have hc : c.testBit i = true := by
    unfold c
    split
    · simp [row.live,frontiers_pass row h.restrictions]
    · exact row.live
  have hd : d.testBit i = true := by
    unfold d
    split
    · simp [hc,orientation_pass row h.restrictions]
    · exact hc
  have hl : l.testBit i = true := by
    unfold l
    split
    · simp [hd,seams_pass ok ha row.live]
    · exact hd
  have hm : m.testBit i = true := by
    unfold m
    split
    · simp [hl,blanks_pass ok hb row.live]
    · exact hl
  have rg : Row {f with live := m} (bits u v U V) i := ⟨row.lt,hm,row.data⟩
  have pg : Represents g (bits u v U V) :=
    ⟨i,rg.drop (lags_pass ok h.signed ha hb _ _)⟩
  change Represents (if st.flags.testBit 4 then compact g else g) _
  split
  · exact pg.compact
  · exact pg

theorem Instance.process (h : Instance s A B u v U V) (repr : Represents f (bits u v U V))
    (steps : List Step) (n : ℕ) :
    Represents (Matrix.process s (lengths u) (lengths v)
      (polynomials s (lengths u) (lengths v)) steps n f) (bits u v U V) := by
  induction steps generalizing f n with
  | nil => exact repr
  | cons t ts ih =>
    rw [Matrix.process]
    split
    · exact repr
    · exact ih (h.step (repr.expand _) _) _

theorem every_pass {ok : ℕ → Bool} {x : ℕ} (hr : r < 2^n) (live : x.testBit r = true)
    (e : every ok n base x = true) : ok (base+r) = true := by
  induction n generalizing base x r with
  | zero =>
    have h : r = 0 := by simpa using hr
    subst r
    have nz : x ≠ 0 := fun eq => by simp [eq] at live
    simpa [every,nz] using e
  | succ n ih =>
    rw [every] at e
    split at e
    · next eq => simp [beq_iff_eq.mp eq] at live
    · rw [Bool.and_eq_true] at e
      let d : ℕ := 1 <<< n
      have defd : d = 2^n := by simp [d,Nat.shiftLeft_eq]
      by_cases low : r < d
      · exact ih (low.trans_eq defd) (by simp only [Nat.testBit_and,ones_bit,live,Bool.true_and,decide_eq_true_eq]; exact low) e.1
      · rw [pow_succ] at hr
        have high : r-d < 2^n := by omega
        have pass : (x >>> d).testBit (r-d) = true := by
          rw [Nat.testBit_shiftRight,Nat.add_sub_of_le (not_lt.mp low)]
          exact live
        rw [show base+r = (base+d)+(r-d) by omega]
        exact ih high pass e.2

theorem fetch_lane {w x m : ℕ} (h : Packed.Lane w r x m) (bound : m < 2^n) :
    fetch n w r x = m := by
  unfold fetch
  rw [show (fun i => x.testBit (r+w*i)) = m.testBit from funext h,Atlas.marks_test bound]

theorem Instance.conclude (h : Instance s A B u v U V) (ok : Atlas.graphs s = true)
    (repr : Represents f (bits u v U V)) (cuts : List ℕ)
    (e : Matrix.conclude s (lengths u) (lengths v)
      (polynomials s (lengths u) (lengths v)) cuts f = true) : Listed s A B := by
  obtain ⟨i,row⟩ := repr
  have good := h.robust
  have nz : f.live ≠ 0 := fun eq => by have := row.live; simp [eq] at this
  let t := polynomials s (lengths u) (lengths v)
  let a := draw f (lengths u) (lengths v) false t
  let b := draw f (lengths u) (lengths v) true t
  obtain ⟨ha,hb⟩ : Shows s i a A ∧ Shows s i b B :=
    draw_pair h.restrictions row good.insideA good.insideB h.binary
  simp only [Matrix.conclude,beq_iff_eq,nz,↓reduceIte,Bool.and_eq_true] at e
  have pa := Packed.lane_pack row.lt ha good.insideA (by simp [a,draw,t,polynomials]) e.1.1
  have pb := Packed.lane_pack row.lt hb good.insideB (by simp [b,draw,t,polynomials]) e.1.2
  have live := Packed.screen_pass ok good row.lt pa pb row.live cuts
  have mem := every_pass (row.lt.trans Nat.lt_log2_self) live e.2
  change allowed s f.width (Packed.pack f.width a) (Packed.pack f.width b) (0+i) = true at mem
  rw [allowed,zero_add,fetch_lane pa (encode_lt good.insideA),
    fetch_lane pb (encode_lt good.insideB),List.contains_iff_mem] at mem
  exact mem

/-- A branch fixes a prefix of the variable order. -/
def Branch (s vbox : Shape) (p : Plan) (n j : ℕ) : Prop :=
  ∀ ⦃A B u v U V⦄, Instance s A B u v U V → lengths v = vbox →
    keyBits (bits u v U V) (prefixKeys p n) = j → Listed s A B

theorem checked {vbox : Shape} {p : Plan} (ok : Atlas.graphs s = true)
    (e : evaluate s vbox p n j = true) : Branch s vbox p n j := by
  intro A B u v U V h boxEq seedEq
  subst vbox j
  rw [evaluate,other_lengths h.signed.split h.robust.positive] at e
  exact h.conclude ok (h.process ⟨_,root_row _ _⟩ _ _) _ e

theorem branch_split {vbox : Shape} {p : Plan} (bound : n < (p.steps.flatMap Step.keys).length)
    (left : Branch s vbox p (n+1) (2*j)) (right : Branch s vbox p (n+1) (2*j+1)) :
    Branch s vbox p n j := by
  intro A B u v U V h boxEq seedEq
  have eq : prefixKeys p (n+1) = (p.steps.flatMap Step.keys)[n] :: prefixKeys p n := by
    rw [prefixKeys,List.take_succ_eq_append_getElem bound,List.reverse_append,List.reverse_singleton]
    rfl
  cases b : bits u v U V (p.steps.flatMap Step.keys)[n] with
  | false => exact left h boxEq (by rw [eq,keyBits,b,seedEq]; simp)
  | true => exact right h boxEq (by rw [eq,keyBits,b,seedEq]; simp [Nat.add_comm])

def Job (s vbox : Shape) : Prop :=
  ∀ ⦃A B u v U V⦄, Instance s A B u v U V → lengths v = vbox → Listed s A B

theorem branch_root {vbox : Shape} {p : Plan} (h : Branch s vbox p 0 0) : Job s vbox :=
  fun _ _ _ _ _ _ d e => h d e (by simp [prefixKeys,keyBits])

end Diffraction.Enumeration.Matrix
