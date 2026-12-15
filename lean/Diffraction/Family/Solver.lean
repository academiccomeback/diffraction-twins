import Diffraction.Family.Linear

/-! The integer functions generating quotient and Bézout witnesses below are
used for speed. Their answers are checked by polynomial identities. -/

set_option autoImplicit false
namespace Diffraction.Family.Packed
open Polynomial

def top (x : ℕ) :=
  let k := if mono 128 ≤ x then 128 else 0
  let k := if mono (k+64) ≤ x then k+64 else k
  let k := if mono (k+32) ≤ x then k+32 else k
  let k := if mono (k+16) ≤ x then k+16 else k
  let k := if mono (k+8) ≤ x then k+8 else k
  let k := if mono (k+4) ≤ x then k+4 else k
  let k := if mono (k+2) ≤ x then k+2 else k
  let k := if mono (k+1) ≤ x then k+1 else k
  k


def reciprocal (b s : ℕ) : ℕ → ℕ
  | 0 => mono 84
  | n+1 =>
    let x := reciprocal b s n
    (mul b (mul x x)) >>> s

def quo (a b : ℕ) :=
  if b == 1 then a else
  let s := 8*(84+top b)
  mul a (reciprocal b s 7) >>> s

def euclid (w : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, a, _ => a
  | n+1, a, b =>
    if a < mono 176 then b else
    if b < mono 176 then a else
    let x := max a b
    let y := min a b
    let z := if ((x ^^^ y) &&& mono 176) == 0 then x ^^^ y else
      if (x &&& mono 176) == 0 then x else y
    let c := if z == y then x else y
    let z' := if z % 2 == 0 then z else z ^^^ w
    euclid w n (z' >>> 8) c

structure Bez where
  g : ℕ
  d : ℕ
  p : ℕ
  q : ℕ
  r : ℕ
  s : ℕ
  f : ℕ

def findBez (u v j : ℕ) : Bez :=
  let z := euclid ((v <<< 704) + u) 172 ((u <<< 1408) + mono 88) ((v <<< 1408) + 1)
  let g := z >>> 1408
  ⟨g, top g, quo u g, quo v g, (z >>> 704) % mono 88, z % mono 88, quo j g⟩

def prepare (u v j : ℕ) (c : Bez) (k : Bool) :=
  bounded c.d c.g && (c.d ≤ 84) && (mono c.d ≤ c.g) && bounded 84 c.p && bounded 84 c.q &&
    (mul c.g c.p == u) && (mul c.g c.q == v) && bounded 84 c.f &&
    (let rest := j ^^^ mul c.g c.f
     if rest == 0 then
       bounded 84 c.r && bounded 84 c.s && ((mul c.p c.r ^^^ mul c.q c.s) == 1) && k
     else rest < mono c.d)

theorem larger {d : ℕ} {f g : F} (hf : f ≠ 0) (h : code f < mono d) (e : mono d ≤ code g)
    (hd : g ∣ f) : False := by
  have hlt : 0 < d := by
    by_contra! hh
    have de : d = 0 := by omega
    apply hf
    ext i
    rw [code_lt.mp h i (by omega), coeff_zero]
  rw [code_lt_iff hlt] at h
  rw [← not_lt, code_lt_iff hlt] at e
  exact e ((natDegree_le_of_dvd hd hf).trans_lt h)

theorem prepare_ok {u v j : F} {c : Bez} {k : Bool} (ht : prepare (code u) (code v) (code j) c k)
    (hu : u ≠ 0) (hv : v ≠ 0) (hd : ∀ g : F, g ∣ u → g ∣ v → g ∣ j) :
    k ∧ ∃ p q g : F, c.p = code p ∧ c.q = code q ∧ g.natDegree < c.d+1 ∧
      u=p*g ∧ v=q*g ∧ p ≠ 0 ∧ q ≠ 0 ∧ g ≠ 0 ∧ IsCoprime p q := by
  unfold prepare at ht
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hg,hm⟩,hl⟩,hp⟩,hq⟩,he⟩,he'⟩,hf⟩,hr⟩ := ht
  obtain ⟨cg,dg⟩ := bounded_ok hg
  obtain ⟨cp,dp⟩ := bounded_ok hp
  obtain ⟨cq,dq⟩ := bounded_ok hq
  obtain ⟨cf,df⟩ := bounded_ok hf
  rw [← cg, ← cp, ← code_mul _ _ (by omega)] at he
  rw [← cg, ← cq, ← code_mul _ _ (by omega)] at he'
  have e := code_inj he
  have e' := code_inj he'
  have ng := left_ne_zero_of_mul (show unpack c.g * unpack c.p ≠ 0 by rw [e]; exact hu)
  have np := right_ne_zero_of_mul (show unpack c.g * unpack c.p ≠ 0 by rw [e]; exact hu)
  have nq := right_ne_zero_of_mul (show unpack c.g * unpack c.q ≠ 0 by rw [e']; exact hv)
  split at hr
  · simp only [Bool.and_eq_true, beq_iff_eq] at hr
    obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,hk⟩ := hr
    obtain ⟨cr,dr⟩ := bounded_ok h₁
    obtain ⟨cs,ds⟩ := bounded_ok h₂
    rw [← cp, ← cq, ← cr, ← cs, ← code_mul _ _ (by omega),
      ← code_mul _ _ (by omega), ← code_add, ← code_one] at h₃
    refine ⟨hk, _, _, _, cp.symm, cq.symm, Nat.lt_succ_of_le dg,
      e.symm.trans (mul_comm _ _), e'.symm.trans (mul_comm _ _), np, nq, ng, ?_⟩
    exact ⟨unpack c.r,unpack c.s,by rw [mul_comm, mul_comm (unpack c.s)]; exact code_inj h₃⟩
  · rename_i hne
    have hd' := hd (unpack c.g) ⟨_,e.symm⟩ ⟨_,e'.symm⟩
    have hdiv := dvd_add hd' (dvd_mul_right (unpack c.g) (unpack c.f))
    rw [← cg, ← cf, ← code_mul _ _ (by omega), ← code_add] at hne hr
    have ne : j + unpack c.g * unpack c.f ≠ 0 := by
      intro heq
      simp [heq] at hne
    exact (larger ne (of_decide_eq_true hr) (by rw [cg]; exact hl) hdiv).elim

abbrev RowTest := ℕ → ℕ → Test

def run (d e t j n u v p q r s z : ℕ) (k : Test) :=
  let a := mul r z
  let b := quo a q
  let c := mul s z ^^^ mul b p
  stream d e j n v q k t u p c (a ^^^ mul b q)

def both (k : RowTest) (d e t j u v : ℕ) (c : Bez) : Bool :=
  run (d+t) e t j (c.d+1) u v c.p c.q c.r c.s c.f (k (d+t) e) &&
  run (e+t) d t j (c.d+1) v u c.q c.p c.s c.r c.f (fun v u b a => k d (e+t) u v a b)

def joint (k : RowTest) (d e t j u v : ℕ) :=
  let c := findBez u v j
  prepare u v j c (both k d e t j u v c)

private theorem coprime_X {a b : F} (h : (a*b).coeff 0 ≠ 0) : IsCoprime X a := by
  have hv : a.coeff 0 ≠ 0 := by
    intro hc
    exact h (X_dvd_iff.mp (dvd_mul_of_dvd_left (X_dvd_iff.mpr hc) _))
  have e := (val_two _).resolve_left hv
  have hd := X_mul_divX_add a
  rw [e, map_one, ← eq_sub_iff_add_eq, CharTwo.sub_eq_add] at hd
  refine ⟨a.divX,1,?_⟩
  rw [mul_comm, hd, one_mul, add_right_comm, CharTwo.add_self_eq_zero, zero_add]

private theorem run_ok {d e t i n r s z : ℕ} {u v p q g a b j : F} {k : Test}
    (hd : d+t ≤ 84) (he : e ≤ 84) (hu : u.natDegree = d) (hv : v.natDegree = e)
    (ha : a.natDegree ≤ d+t) (hb : b.natDegree ≤ e)
    (hj : a*v+b*(u*X^i)=j) (hi : i ≤ t)
    (hU : u=p*g) (hV : v=q*g) (hp : p ≠ 0) (hq : q ≠ 0) (hg : g ≠ 0)
    (hc : IsCoprime p q) (hv0 : v.coeff 0 ≠ 0) (hn : g.natDegree < n)
    (ht : run (d+t) e t (code j) n (code u) (code v) (code p) (code q) r s z k) :
    k (code (u*X^i)) (code v) (code a) (code b) :=
  stream_ok hd he (by omega) hv ha hb hj hU hV hp hq hg hc
    (coprime_X (b := g) (hV ▸ hv0)) hn hi ht

theorem joint_left {d e t i : ℕ} {u v a b j : F} {k : RowTest}
    (hd : d+t ≤ 84) (he : e ≤ 84) (hu : u.natDegree = d) (hv : v.natDegree = e)
    (ha : a.natDegree ≤ d+t) (hb : b.natDegree ≤ e) (hu0 : u.coeff 0 ≠ 0) (hv0 : v.coeff 0 ≠ 0)
    (hj : a*v+b*(u*X^i)=j) (hi : i ≤ t)
    (ht : joint k d e t (code j) (code u) (code v)) :
    k (d+t) e (code (u*X^i)) (code v) (code a) (code b) := by
  unfold joint at ht
  have div (g : F) (h : g ∣ u) (h' : g ∣ v) : g ∣ j := hj ▸
    dvd_add (dvd_mul_of_dvd_right h' _) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h _) _)
  obtain ⟨h,p,q,g,ep,eq,hn,hU,hV,hp,hq,hg,hc⟩ :=
    prepare_ok ht (by intro e; simp [e] at hu0) (by intro e; simp [e] at hv0) div
  rw [both, Bool.and_eq_true, ep, eq] at h
  exact run_ok hd he hu hv ha hb hj hi hU hV hp hq hg hc hv0 hn h.1

theorem joint_right {d e t i : ℕ} {u v a b j : F} {k : RowTest}
    (hd : d ≤ 84) (he : e+t ≤ 84) (hu : u.natDegree = d) (hv : v.natDegree = e)
    (ha : a.natDegree ≤ d) (hb : b.natDegree ≤ e+t) (hu0 : u.coeff 0 ≠ 0) (hv0 : v.coeff 0 ≠ 0)
    (hj : a*(v*X^i)+b*u=j) (hi : i ≤ t)
    (ht : joint k d e t (code j) (code u) (code v)) :
    k d (e+t) (code u) (code (v*X^i)) (code a) (code b) := by
  unfold joint at ht
  have div (g : F) (h : g ∣ u) (h' : g ∣ v) : g ∣ j := hj ▸
    dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h' _) _) (dvd_mul_of_dvd_right h _)
  obtain ⟨h,p,q,g,ep,eq,hn,hU,hV,hp,hq,hg,hc⟩ :=
    prepare_ok ht (by intro e; simp [e] at hu0) (by intro e; simp [e] at hv0) div
  rw [both, Bool.and_eq_true, ep, eq] at h
  rw [add_comm] at hj
  exact run_ok he hd hv hu hb ha hj hi hV hU hq hp hg hc.symm hu0 hn h.2

