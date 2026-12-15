import Diffraction.Recovery.ShotWindow

/-!
# Integer enclosures of Poisson probabilities

The sequence starts at its mode with the exact value Q. Multiplying by
each outward recurrence ratio and rounding down adds at most one unit
of uncertainty, since neither ratio exceeds one. Thus an n-step running
sum has error at most n² units before the tails are bounded.
-/

set_option autoImplicit false
namespace Diffraction.Recovery.Shot

def Q : ℕ := 10^30

structure Result where
  mass : ℕ
  bad : ℕ
  last : ℕ

namespace Dir

def num (d : Dir) (m n : ℕ) : ℕ :=
  match d with
  | .down => m-n
  | .up => m

def den (d : Dir) (m n : ℕ) : ℕ :=
  match d with
  | .down => m
  | .up => m+n+1

def scan (d : Dir) (p : ℕ → Bool) (m : ℕ) : ℕ → Result
  | 0 => ⟨0,0,Q⟩
  | n+1 =>
    let r := scan d p m n
    let v := r.last * d.num m n / d.den m n
    ⟨r.mass + v,r.bad + (if p (d.idx m (n+1)) then v else 0),v⟩

end Dir

variable {m n a b c e : ℕ} {x y : ℝ}

def Encloses (a e : ℕ) (x : ℝ) : Prop := (a:ℝ) ≤ x ∧ x ≤ a+e

theorem Encloses.zero (n : ℕ) : Encloses n 0 n := by simp [Encloses]

theorem Encloses.next (h : Encloses a n x) (hb : b ≤ c) (hc : 0 < c)
    (he : y*c = x*b) : Encloses (a*b/c) (n+1) y := by
  have r : 0 < (c:ℝ) := by exact_mod_cast hc
  have t : (b:ℝ) ≤ c := by exact_mod_cast hb
  have lo : ((a*b/c:ℕ):ℝ)*c ≤ (a:ℝ)*b := by
    exact_mod_cast (Nat.div_mul_le_self (a*b) c)
  have hi : (a:ℝ)*b < ((a*b/c:ℕ):ℝ)*c+c := by
    exact_mod_cast (Nat.lt_div_mul_add (a := a*b) hc)
  constructor
  · apply (mul_le_mul_iff_left₀ r).mp
    rw [he]
    exact lo.trans (mul_le_mul_of_nonneg_right h.1 (Nat.cast_nonneg _))
  · apply (mul_le_mul_iff_left₀ r).mp
    rw [he,Nat.cast_add,Nat.cast_one]
    have h1 := mul_le_mul_of_nonneg_right h.2 (Nat.cast_nonneg (α := ℝ) b)
    have h2 := mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α := ℝ) n)
    linarith

theorem Encloses.accumulate (hx : Encloses a (n^2) x) (hy : Encloses b (n+1) y) :
    Encloses (a+b) ((n+1)^2) (x+y) := by
  unfold Encloses at *
  push_cast at *
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n]

theorem Encloses.ite (hx : Encloses a e x) (flag : Bool) :
    Encloses (if flag then a else 0) e (if flag then x else 0) := by
  cases flag
  · simp [Encloses]
  exact hx

variable {f : ℕ → ℝ}

theorem Law.move (h : Law m f) (d : Dir) (hn : n+1 ≤ m) :
    f (d.idx m (n+1)) * d.den m n = f (d.idx m n) * d.num m n := by
  cases d with
  | up =>
    simp only [Dir.idx,Dir.num,Dir.den,Nat.cast_add,Nat.cast_one,← Nat.add_assoc]
    have e := h.step (m+n)
    rw [Nat.cast_add] at e
    linarith
  | down =>
    have e := h.step (m-(n+1))
    rw [← Nat.cast_one (R := ℝ),← Nat.cast_add,show m-(n+1)+1=m-n by omega] at e
    simp only [Dir.idx,Dir.num,Dir.den]
    linarith

theorem Law.scan (h : Law m f) (hf : f m = Q) (hm : 0 < m)
    (d : Dir) (p : ℕ → Bool) (hn : n ≤ m) :
    let r := d.scan p m n
    Encloses r.last n (f (d.idx m n)) ∧
    Encloses r.mass (n^2) (d.side m n f) ∧
    Encloses r.bad (n^2) (d.side m n (restrict p f)) := by
  induction n with
  | zero =>
    cases d <;> simp [Dir.scan,Dir.idx,Dir.side,hf,Encloses]
  | succ n ih =>
    obtain ⟨h1,h2,h3⟩ := ih (by omega)
    have hn' : d.num m n ≤ d.den m n := by
      cases d <;> simp [Dir.num,Dir.den]
      omega
    have hd : 0 < d.den m n := by cases d <;> simp [Dir.den,hm]
    have t := h1.next hn' hd (h.move d hn)
    rw [Dir.scan,Dir.side_succ,Dir.side_succ]
    exact ⟨t,h2.accumulate t,h3.accumulate (t.ite _)⟩

end Diffraction.Recovery.Shot

