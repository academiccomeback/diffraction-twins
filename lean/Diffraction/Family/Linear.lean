import Diffraction.Family.Splits

/-! Linear equations for binary row polynomials. A verified particular solution
and a pair of coprime cofactors suffice to enumerate the entire affine space
of degree-bounded solutions. -/

set_option autoImplicit false
namespace Diffraction.Family.Packed
open Polynomial


def offsets (k : ℕ → ℕ → Bool) : ℕ → Test
  | 0, _, _, a, b => k a b
  | n+1, p, q, a, b =>
    offsets k n (p <<< 8) (q <<< 8) a b &&
    offsets k n (p <<< 8) (q <<< 8) (a ^^^ p) (b ^^^ q)

theorem code_step (p : F) : code (p*X) = code p <<< 8 := by simpa using code_shift p 1

private theorem offsets_ok {p q a b r : F} {n : ℕ} {k : ℕ → ℕ → Bool}
    (h : offsets k n (code p) (code q) (code a) (code b))
    (hr : r = 0 ∨ r.natDegree < n) :
    k (code (a+p*r)) (code (b+q*r)) := by
  induction n generalizing p q a b r with
  | zero =>
    have er := hr.resolve_right (Nat.not_lt_zero _)
    simpa [er] using (show k (code a) (code b) from h)
  | succ n ih =>
    have e : r.natDegree ≤ n := by
      rcases hr with hr | hr
      · simp [hr]
      · omega
    have hr' : r.divX = 0 ∨ r.divX.natDegree < n := by
      rcases n with _|n
      · left
        ext i
        rw [coeff_divX, coeff_eq_zero_of_natDegree_lt (by omega), coeff_zero]
      · right
        have hdiv := drop_le 1 r
        change r.divX.natDegree ≤ r.natDegree - 1 at hdiv
        omega
    rw [offsets, Bool.and_eq_true, ← code_step, ← code_step, ← code_add, ← code_add] at h
    have hr0 := X_mul_divX_add r
    rcases val_two (r.coeff 0) with h0 | h0
    · rw [h0, map_zero, add_zero] at hr0
      simpa only [mul_assoc, hr0] using ih h.1 hr'
    · rw [h0, map_one] at hr0
      have e' (a p : F) : a+p+p*X*r.divX = a+p*r := by
        conv_rhs => rw [← hr0]
        ring
      simpa only [e'] using ih h.2 hr'

private theorem parameter {p q a b A B : F} {n : ℕ}
    (hp : p ≠ 0) (hc : IsCoprime p q) (hn : q ≠ 0) (he : a*q+b*p=A*q+B*p)
    (hb : b.natDegree < n + q.natDegree) (hB : B.natDegree < n + q.natDegree) :
    ∃ r : F, (r = 0 ∨ r.natDegree < n) ∧ a+p*r=A ∧ b+q*r=B := by
  have h : (A+a)*q=(B+b)*p := by
    have e : (A-a)*q=(b-B)*p := by
      rw [sub_mul, sub_mul]
      exact sub_eq_sub_iff_add_eq_add.mpr (he.symm.trans (add_comm _ _))
    simpa [CharTwo.sub_eq_add, add_comm] using e
  obtain ⟨r,hr⟩ := hc.dvd_of_dvd_mul_right (y := A+a) (h ▸ dvd_mul_left p (B+b))
  have hr' : B+b=q*r := by
    rw [hr, mul_assoc, mul_comm r q, mul_comm p, mul_left_inj' hp] at h
    exact h.symm
  refine ⟨r,?_,?_,?_⟩
  · by_cases h0 : r = 0
    · exact Or.inl h0
    right
    have hl := (natDegree_add_le B b).trans_lt (max_lt hB hb)
    rw [hr', natDegree_mul hn h0] at hl
    omega
  · rw [← hr, add_left_comm, CharTwo.add_self_eq_zero, add_zero]
  · rw [← hr', add_left_comm, CharTwo.add_self_eq_zero, add_zero]

def layer (d e j n u v p q a b : ℕ) (k : Test) : Bool :=
  bounded d a && bounded e b && ((mul a v ^^^ mul b u) == j) &&
    offsets (k u v) n p q a b

theorem layer_ok {d e n x y : ℕ} {k : Test} {p q g u v a b j : F}
    (hd : d ≤ 84) (he : e ≤ 84) (hu : u.natDegree ≤ d) (hv : v.natDegree = e)
    (_ha : a.natDegree ≤ d) (hb : b.natDegree ≤ e) (hj : a*v+b*u=j)
    (hU : u=p*g) (hV : v=q*g) (hp : p ≠ 0) (hq : q ≠ 0) (hg : g ≠ 0)
    (hc : IsCoprime p q) (hn : g.natDegree < n)
    (ht : layer d e (code j) n (code u) (code v) (code p) (code q) x y k) :
    k (code u) (code v) (code a) (code b) := by
  simp only [layer, Bool.and_eq_true, beq_iff_eq] at ht
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := ht
  obtain ⟨cx,dx⟩ := bounded_ok h₁
  obtain ⟨cy,dy⟩ := bounded_ok h₂
  rw [← cx, ← cy, ← code_mul _ _ (by omega), ← code_mul _ _ (by omega), ← code_add] at h₃
  have eq := (code_inj h₃).trans hj.symm
  rw [hV,hU,← mul_assoc,← mul_assoc (unpack y),← mul_assoc a,← mul_assoc b,
    ← add_mul,← add_mul,mul_left_inj' hg] at eq
  rw [hV, natDegree_mul hq hg] at hv
  obtain ⟨r,hr,ef,ef'⟩ := parameter hp hc hq eq (n := n) (by omega) (by omega)
  rw [← cx, ← cy] at h₄
  simpa only [ef, ef'] using offsets_ok h₄ hr

/-- Each step moves the origin of one factor by a place. The recurrence
for the particular solution is checked anew by `layer` at each step. -/
def stream (d e j n v q : ℕ) (k : Test) : ℕ → Test
  | 0, u, p, a, b => layer d e j n u v p q a b k
  | s+1, u, p, a, b =>
    let x := if b % 2 == 0 then a else a ^^^ p
    let y := if b % 2 == 0 then b else b ^^^ q
    layer d e j n u v p q a b k && stream d e j n v q k s (u <<< 8) (p <<< 8) x (y >>> 8)

theorem stream_ok {d e n x y s i : ℕ} {k : Test} {p q g u v a b j : F}
    (hd : d ≤ 84) (he : e ≤ 84) (hu : u.natDegree + s ≤ d) (hv : v.natDegree = e)
    (ha : a.natDegree ≤ d) (hb : b.natDegree ≤ e) (hj : a*v+b*(u*X^i)=j)
    (hU : u=p*g) (hV : v=q*g) (hp : p ≠ 0) (hq : q ≠ 0) (hg : g ≠ 0)
    (hc : IsCoprime p q) (hx : IsCoprime X q) (hn : g.natDegree < n) (hi : i ≤ s)
    (ht : stream d e (code j) n (code v) (code q) k s (code u) (code p) x y) :
    k (code (u*X^i)) (code v) (code a) (code b) := by
  induction s generalizing i u p x y with
  | zero =>
    have ei : i = 0 := by omega
    rw [ei, pow_zero, mul_one] at hj ⊢
    exact layer_ok hd he (by omega) hv ha hb hj hU hV hp hq hg hc hn ht
  | succ s ih =>
    rw [stream] at ht
    simp only [Bool.and_eq_true, ← code_step] at ht
    rcases i with _|i
    · rw [pow_zero, mul_one] at hj ⊢
      exact layer_ok hd he (by omega) hv ha hb hj hU hV hp hq hg hc hn ht.1
    · rw [pow_succ', ← mul_assoc u] at hj ⊢
      have hux : (u*X).natDegree ≤ u.natDegree+1 := natDegree_mul_le.trans (by simp)
      exact ih (u := u*X) (p := p*X) (i := i) (by omega) hj (by rw [hU, mul_right_comm]) (mul_ne_zero hp X_ne_zero)
        (hc.mul_left hx) (by omega) ht.2

