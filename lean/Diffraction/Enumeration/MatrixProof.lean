import Diffraction.Enumeration.Matrix
import Mathlib.Tactic.Ring

/-! Each table operation preserves every matching assignment. The proofs
make no assumptions about the efficiency of the compaction heuristic. -/
set_option autoImplicit false
namespace Diffraction.Enumeration.Matrix

abbrev Assignment := ℕ → Bool

def Agrees (ω : Assignment) (i : ℕ) (c : Cols) : Prop :=
  ∀ p ∈ c, p.2.testBit i = ω p.1

structure Row (f : Table) (ω : Assignment) (i : ℕ) : Prop where
  lt : i < f.width
  live : f.live.testBit i = true
  data : Agrees ω i f.cols

def Represents (f : Table) (ω : Assignment) : Prop := ∃ i, Row f ω i

variable {f : Table} {ω : Assignment} {i k x : ℕ} {c : Cols}

@[simp] theorem ones_bit (n i : ℕ) : (ones n).testBit i = decide (i < n) := by
  simp [ones,Nat.shiftLeft_eq]

theorem Agrees.read (h : Agrees ω i c) (v : lookup c k = some x) :
    x.testBit i = ω k := by
  induction c with
  | nil => simp [lookup] at v
  | cons p c ih =>
    rcases p with ⟨l,y⟩
    rw [lookup] at v
    split at v
    · next e =>
        rw [beq_iff_eq] at e
        rw [Option.some.inj v] at h
        exact e.symm ▸ h _ List.mem_cons_self
    · exact ih (fun p hp => h p (List.mem_cons_of_mem _ hp)) v

theorem Row.read (h : Row f ω i) (v : lookup f.cols k = some x) :
    x.testBit i = ω k := h.data.read v

theorem Row.keep (h : Row f ω i) {q : ℕ} (ok : q.testBit i = true) :
    Row (Matrix.keep f q) ω i :=
  ⟨h.lt,by simp [Matrix.keep,h.live,ok],h.data⟩

theorem Row.drop (h : Row f ω i) {q : ℕ} (ok : q.testBit i = false) :
    Row (Matrix.drop f q) ω i :=
  ⟨h.lt,by simp [Matrix.drop,h.live,ok],h.data⟩

def keyBits (ω : Assignment) : List ℕ → ℕ
  | [] => 0
  | k :: rest => (ω k).toNat + 2*keyBits ω rest

theorem keyBits_lt (ω : Assignment) (keys : List ℕ) : keyBits ω keys < 2^keys.length := by
  induction keys with
  | nil => simp [keyBits]
  | cons k rest ih =>
    rw [keyBits,List.length_cons,pow_succ]
    have : (ω k).toNat < 2 := by cases ω k <;> decide
    omega

theorem root_row (ω : Assignment) (keys : List ℕ) :
    Row (root keys (keyBits ω keys)) ω 0 := by
  refine ⟨Nat.zero_lt_one,Nat.testBit_one_zero,?_⟩
  change Agrees ω 0 (seed keys (keyBits ω keys))
  induction keys with
  | nil => simp [Agrees,seed]
  | cons k rest ih =>
    rw [keyBits,seed,Nat.and_one_is_mod,Nat.add_mul_mod_self_left,
      Nat.shiftRight_eq_div_pow,pow_one,Nat.add_mul_div_left _ _ (by decide)]
    have sm : (ω k).toNat < 2 := by cases ω k <;> decide
    rw [Nat.div_eq_of_lt sm,zero_add,Nat.mod_eq_of_lt sm]
    intro p hp
    rcases List.mem_cons.mp hp with rfl | h
    · change (ω k).toNat.testBit 0 = ω k
      cases ω k <;> decide
    · exact ih _ h

theorem twice_low {n i : ℕ} (h : i < n) (x : ℕ) :
    (twice n x).testBit i = x.testBit i := by
  simp [twice,h,not_le.mpr h]

theorem twice_high (n i x : ℕ) :
    (twice n x).testBit (n+i) = x.testBit i := by
  simp [twice]

theorem Row.add (h : Row f ω i) (k : ℕ) : Represents (Matrix.add f k) ω := by
  rcases (show ω k = false ∨ ω k = true by cases ω k <;> simp) with zero | one
  · refine ⟨i,?_,(twice_low h.lt _).trans h.live,?_⟩
    · change i < 2*f.width
      have := h.lt
      omega
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · simp [zero,not_le.mpr h.lt]
      · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
        exact (twice_low h.lt _).trans (h.data q hq)
  · refine ⟨f.width+i,?_,(twice_high _ _ _).trans h.live,?_⟩
    · change f.width+i < 2*f.width
      have := h.lt
      omega
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · simp [one,h.live]
      · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
        exact (twice_high _ _ _).trans (h.data q hq)

theorem Represents.expand (h : Represents f ω) (keys : List ℕ) :
    Represents (Matrix.expand f keys) ω := by
  induction keys generalizing f with
  | nil => exact h
  | cons k rest ih =>
    obtain ⟨_,r⟩ := h
    exact ih (r.add k)

theorem Represents.slide (h : Represents f ω) (mark dist : ℕ) :
    Represents (Matrix.slide f mark dist) ω := by
  unfold Matrix.slide
  dsimp only
  split
  · exact h
  split
  · next ok =>
    rw [Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at ok
    obtain ⟨i,r⟩ := h
    have low := congrArg (fun n : ℕ => n.testBit i) ok.1
    have dis (j : ℕ) := congrArg (fun n : ℕ => n.testBit j) ok.2
    rcases (show mark.testBit i = false ∨ mark.testBit i = true by cases mark.testBit i <;> simp) with no | yes
    · have ne := dis i
      simp only [Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_xor,r.live,no,
        Bool.and_false,Bool.true_bne,Bool.not_false,Bool.and_true,Nat.zero_testBit] at ne
      refine ⟨i,r.lt,?_,?_⟩
      · simp [r.live,no]
      · intro p hp
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
        simp [Nat.testBit_shiftRight,r.live,no,ne,r.data q hq]
    · have le : dist ≤ i := by
        by_contra! hi
        simp [r.live,yes,hi] at low
      have sub : dist + (i-dist) = i := by omega
      have ne := dis (i-dist)
      simp only [Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_xor,sub,r.live,yes,
        Bool.and_true,Bool.true_and,Nat.zero_testBit] at ne
      refine ⟨i-dist,lt_of_le_of_lt (Nat.sub_le _ _) r.lt,?_,?_⟩
      · simp [sub,r.live,yes]
      · intro p hp
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
        simp [Nat.testBit_shiftRight,sub,r.live,yes,ne,r.data q hq]
  · exact h

theorem Represents.squeeze (h : Represents f ω) (height fuel step holes : ℕ) :
    Represents (Matrix.squeeze height fuel step holes f) ω := by
  induction fuel generalizing f step holes with
  | zero => exact h
  | succ k ih =>
    rw [Matrix.squeeze]
    split
    · exact h
    · exact ih (h.slide _ _) _ _

theorem Represents.trim (h : Represents f ω) (height : ℕ) :
    Represents (Matrix.trim height f) ω := by
  unfold Matrix.trim
  dsimp only
  split
  · next e =>
    obtain ⟨i,r⟩ := h
    refine ⟨i,?_,r.live,r.data⟩
    let n := extent height f.live
    change i < n
    by_contra! low
    have eq := congrArg (fun x : ℕ => x.testBit (i-n)) (beq_iff_eq.mp e)
    change (f.live >>> n).testBit (i-n) = (0:ℕ).testBit (i-n) at eq
    rw [Nat.testBit_shiftRight,Nat.add_sub_of_le low,r.live,Nat.zero_testBit] at eq
    contradiction
  · exact h

theorem Represents.compact (h : Represents f ω) : Represents (Matrix.compact f) ω := by
  rw [Matrix.compact]
  split
  · next e =>
    obtain ⟨i,r⟩ := h
    have := r.live
    simp [beq_iff_eq.mp e] at this
  · exact (h.squeeze _ _ _ _).trim _

end Diffraction.Enumeration.Matrix
