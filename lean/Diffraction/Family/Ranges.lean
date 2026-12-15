import Diffraction.Family.Filter

/-! Small independent kernel checks can be combined into ranges without
making trust depend on the program preparing their witnesses. -/

set_option autoImplicit false
namespace Diffraction.Family.Packed

def target (t d j k : ℕ) :=
  mono d ^^^ 1 ^^^ (if t ≥ 3 then mono j else 0) ^^^ (if t ≥ 4 then mono k else 0)

def Recorded (t d j k : ℕ) : Prop :=
  ∃ s : List ℕ, allSplits (testFactors t) (target t d j k) s

def Band (q : ℕ → Prop) (a b : ℕ) : Prop := ∀ i : ℕ, a ≤ i → i < b → q i

theorem Band.join {q : ℕ → Prop} {a b c : ℕ} (h₁ : Band q a b) (h₂ : Band q b c) :
    Band q a c := by
  intro i hi hi'
  rcases lt_or_ge i b with h | h
  · exact h₁ i hi h
  · exact h₂ i h hi'

theorem Band.single {q : ℕ → Prop} {a : ℕ} (h : q a) : Band q a (a+1) := by
  intro i hi hi'
  rwa [show i=a by omega]

def checkSeq (t : ℕ) (f : ℕ → ℕ) : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | i, s::l => allSplits (testFactors t) (f i) s && checkSeq t f (i+1) l

theorem checked {t : ℕ} {f : ℕ → ℕ} {a : ℕ} {l : List (List ℕ)}
    (h : checkSeq t f a l) :
    Band (fun i => ∃ s : List ℕ, allSplits (testFactors t) (f i) s) a (a+l.length) := by
  induction l generalizing a with
  | nil =>
    intro i hi hi'
    simp at hi'
    omega
  | cons s l ih =>
    rw [checkSeq, Bool.and_eq_true] at h
    rw [List.length_cons, show a+(l.length+1) = a+1+l.length by omega]
    exact Band.join (Band.single ⟨s,h.1⟩) (ih h.2)

def Binom (d : ℕ) := Recorded 2 d 0 0
def Trinom (d : ℕ) := Band (fun j => Recorded 3 d j 0) 1 (d/2+1)
def Four (d : ℕ) := Band (fun j => Band (Recorded 4 d j) (j+1) (d-j+1)) 1 ((d-1)/2+1)

theorem checkB {a : ℕ} (l : List (List ℕ)) (h : checkSeq 2 (fun i => target 2 i 0 0) a l) :
    Band Binom a (a+l.length) := checked h

theorem checkT (d a : ℕ) (l : List (List ℕ)) (h : checkSeq 3 (fun j => target 3 d j 0) a l) :
    Band (fun j => Recorded 3 d j 0) a (a+l.length) := checked h

theorem checkF (d j a : ℕ) (l : List (List ℕ)) (h : checkSeq 4 (target 4 d j) a l) :
    Band (Recorded 4 d j) a (a+l.length) := checked h

