import Diffraction.Family.Bulk

/-! The large four-term cases use the bit-parallel test for affine
solution spaces of dimension at least eight. -/
set_option autoImplicit false
namespace Diffraction.Family.Packed.Fast
open Polynomial

structure Good (u v a b : F) : Prop where
  d₁ : (a*b).natDegree < 84
  d₂ : ((a+u)*(b+v)).natDegree < 84
  ok : ∃ w g : ℕ, sizes 4 w g (weight (a*b)) (weight ((a+u)*(b+v)))

theorem Good.swap {u v a b : F} (h : Good u v a b) : Good v u b a := by
  refine ⟨?_,?_,?_⟩
  · rw [mul_comm]
    exact h.d₁
  · rw [mul_comm]
    exact h.d₂
  · rw [mul_comm b, mul_comm (b+v)]
    exact h.ok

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
  if n < 8 then Packed.layer d e j n u v p q a b k else
  bounded d a && bounded e b && ((mul a v ^^^ mul b u) == j) &&
    wideOffsets (k u v) u v n p q a b

theorem layer_ok {d e n x y : ℕ} {k : Test} {p q g u v a b j : F}
    (hd : d ≤ 84) (he : e ≤ 84) (hu : u.natDegree ≤ d) (hv : v.natDegree = e)
    (_ha : a.natDegree ≤ d) (hb : b.natDegree ≤ e) (hj : a*v+b*u=j)
    (hU : u=p*g) (hV : v=q*g) (hp : p ≠ 0) (hq : q ≠ 0) (hg : g ≠ 0)
    (hc : IsCoprime p q) (hn : g.natDegree < n)
    (good : Good u v a b)
    (ht : layer d e (code j) n (code u) (code v) (code p) (code q) x y k) :
    k (code u) (code v) (code a) (code b) := by
  unfold layer at ht
  split at ht
  · exact Packed.layer_ok hd he hu hv _ha hb hj hU hV hp hq hg hc hn ht
  simp only [Bool.and_eq_true, beq_iff_eq] at ht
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
  rw [hU,natDegree_mul hp hg] at hu
  obtain ⟨w,t,hwt⟩ := good.ok
  have d₁ := good.d₁
  have d₂ := good.d₂
  rw [← ef, ← ef'] at hwt d₁ d₂ ⊢
  exact wideOffsets_ok hr hU hV (by omega) (by omega) (by rw [hU,natDegree_mul hp hg];omega)
    (by rw [hV,natDegree_mul hq hg];omega) (by omega) (by omega) d₁ d₂ hwt h₄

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
    (good : Good (u*X^i) v a b)
    (ht : stream d e (code j) n (code v) (code q) k s (code u) (code p) x y) :
    k (code (u*X^i)) (code v) (code a) (code b) := by
  induction s generalizing i u p x y with
  | zero =>
    have ei : i = 0 := by omega
    rw [ei, pow_zero, mul_one] at hj good ⊢
    exact layer_ok hd he (by omega) hv ha hb hj hU hV hp hq hg hc hn good ht
  | succ s ih =>
    rw [stream] at ht
    simp only [Bool.and_eq_true, ← code_step] at ht
    rcases i with _|i
    · rw [pow_zero, mul_one] at hj good ⊢
      exact layer_ok hd he (by omega) hv ha hb hj hU hV hp hq hg hc hn good ht.1
    · rw [pow_succ', ← mul_assoc u] at hj good ⊢
      have hux : (u*X).natDegree ≤ u.natDegree+1 := natDegree_mul_le.trans (by simp)
      exact ih (u := u*X) (p := p*X) (i := i) (by omega) hj (by rw [hU, mul_right_comm]) (mul_ne_zero hp X_ne_zero)
        (hc.mul_left hx) (by omega) good ht.2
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
    (good : Good (u*X^i) v a b)
    (ht : run (d+t) e t (code j) n (code u) (code v) (code p) (code q) r s z k) :
    k (code (u*X^i)) (code v) (code a) (code b) :=
  stream_ok hd he (by omega) hv ha hb hj hU hV hp hq hg hc
    (coprime_X (b := g) (hV ▸ hv0)) hn hi good ht

theorem joint_left {d e t i : ℕ} {u v a b j : F} {k : RowTest}
    (hd : d+t ≤ 84) (he : e ≤ 84) (hu : u.natDegree = d) (hv : v.natDegree = e)
    (ha : a.natDegree ≤ d+t) (hb : b.natDegree ≤ e) (hu0 : u.coeff 0 ≠ 0) (hv0 : v.coeff 0 ≠ 0)
    (hj : a*v+b*(u*X^i)=j) (hi : i ≤ t)
    (good : Good (u*X^i) v a b)
    (ht : joint k d e t (code j) (code u) (code v)) :
    k (d+t) e (code (u*X^i)) (code v) (code a) (code b) := by
  unfold joint at ht
  have div (g : F) (h : g ∣ u) (h' : g ∣ v) : g ∣ j := hj ▸
    dvd_add (dvd_mul_of_dvd_right h' _) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h _) _)
  obtain ⟨h,p,q,g,ep,eq,hn,hU,hV,hp,hq,hg,hc⟩ :=
    prepare_ok ht (by intro e; simp [e] at hu0) (by intro e; simp [e] at hv0) div
  rw [both, Bool.and_eq_true, ep, eq] at h
  exact run_ok hd he hu hv ha hb hj hi hU hV hp hq hg hc hv0 hn good h.1

theorem joint_right {d e t i : ℕ} {u v a b j : F} {k : RowTest}
    (hd : d ≤ 84) (he : e+t ≤ 84) (hu : u.natDegree = d) (hv : v.natDegree = e)
    (ha : a.natDegree ≤ d) (hb : b.natDegree ≤ e+t) (hu0 : u.coeff 0 ≠ 0) (hv0 : v.coeff 0 ≠ 0)
    (hj : a*(v*X^i)+b*u=j) (hi : i ≤ t)
    (good : Good u (v*X^i) a b)
    (ht : joint k d e t (code j) (code u) (code v)) :
    k d (e+t) (code u) (code (v*X^i)) (code a) (code b) := by
  unfold joint at ht
  have div (g : F) (h : g ∣ u) (h' : g ∣ v) : g ∣ j := hj ▸
    dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h' _) _) (dvd_mul_of_dvd_right h _)
  obtain ⟨h,p,q,g,ep,eq,hn,hU,hV,hp,hq,hg,hc⟩ :=
    prepare_ok ht (by intro e; simp [e] at hu0) (by intro e; simp [e] at hv0) div
  rw [both, Bool.and_eq_true, ep, eq] at h
  rw [add_comm] at hj
  exact run_ok he hd hv hu hb ha hj hi hV hU hq hp hg hc.symm hu0 hn good.swap h.2

def tryFour : Test := fun d e u v =>
  let g := if wt (mul u v) == 44 then 10 else 11
  let w := 7*g+5
  joint (rowsTest 4 w g) d e (w-1-(d+e)) (mask w) u v

theorem try_ok {s : State} {w g : ℕ} {u v : F} (h : Aligned s u v)
    (hs : s.Fits w g 4) (ht : tryFour u.natDegree v.natDegree (code u) (code v)) :
    matchRows w g s.rows := by
  have hsize := hs.bound
  have low := h.degrees
  have hval : wt (mul (code u) (code v)) = 4*g+4 := by
    rw [← code_mul _ _ (by omega),code_wt _ (natDegree_mul_le.trans_lt (by omega))]
    exact h.weights.1.symm.trans hs.oddP
  have h₀ : (g=10 ∨ g=11) ∧ w=7*g+5 := by have := hs.profile.cases; omega
  have heq : (if wt (mul (code u) (code v)) == 44 then 10 else 11) = g := by
    rw [hval]
    rcases h₀.1 with e|e <;> subst g <;> rfl
  have good : Good s.u s.v s.x s.y :=
    ⟨hs.degA.trans_lt (by omega), hs.degC.trans_lt (by omega), w, g, hs.profile.pair⟩
  unfold tryFour at ht
  simp only [heq,← h₀.2,← code_bar] at ht
  have hw := hs.width
  apply hs.checkedRows
  cases h.shift with
  | left i r a b d e hi =>
    rw [a,b] at good
    rw [a,b,d,e]
    rw [show w-1-(u.natDegree+v.natDegree)=r by omega] at ht
    have hr := hs.full
    rw [a,b,mul_comm _ s.y] at hr
    exact joint_left (by omega) (by omega) rfl rfl (d ▸ hs.hx) (e ▸ hs.hy) h.hu h.hv hr hi good ht
  | right i r a b d e hi =>
    rw [a,b] at good
    rw [a,b,d,e]
    rw [show w-1-(u.natDegree+v.natDegree)=r by omega] at ht
    have hr := hs.full
    rw [a,b,mul_comm _ s.y] at hr
    exact joint_right (by omega) (by omega) rfl rfl (d ▸ hs.hx) (e ▸ hs.hy) h.hu h.hv hr hi good ht

theorem quad_pass {d j k : ℕ} {a b : List ℕ} (h : pass tryFour d j k a b) :
    Quad d j k := by
  intro s w g u v hf ha hd hj hjk hkd hs
  have hw := hf.width
  have hb := hf.bound
  have hw' := ha.degrees
  have hp : (u*v).natDegree ≤ d := natDegree_mul_le.trans hd.ge
  have hwgt : wt (code (u*v))=4*g+4 := by
    rw [code_wt _ (by omega)]
    exact ha.weights.1.symm.trans hf.oddP
  have hg : (g=10 ∨ g=11) ∧ w=7*g+5 := by have := hf.profile.cases; omega
  have he : candidate d (code (u*v)) := by
    rw [candidate, hwgt]
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
    omega
  have ht : code (sparse u v)=target 4 d j k := by simp [hs,four,code_add,target]
  have he' : candidate d (code (u*reflect (reflect v.natDegree v).natDegree (reflect v.natDegree v))) := by
    rw [refl_deg ha.hv,reflect_reflect]
    exact he
  have h' := passed h ht he'
  rw [refl_deg ha.hv, reflect_reflect] at h'
  split at h'
  · rename_i eq
    have ew : (if wt (code (u*v)) == 44 then 75 else 82) = w := by
      rw [hwgt]
      split <;> simp_all only [beq_iff_eq] <;> omega
    rw [ew,← ht] at h'
    have hdvd := selfDvd hf ha (j := j) (k := k) (by rwa [← hd])
      ((beq_iff_eq.mp eq).trans hd)
    exact (excludes_ok (by omega) (by omega) (by omega) (by omega)
      (ha.sparse_degree.trans hd.symm) hp hdvd h').elim
  · exact try_ok ha hf h'

def series (d j : ℕ) : ℕ → List (List ℕ × List ℕ) → Bool
  | _, [] => true
  | k, (a,b)::t => pass tryFour d j k a b && series d j (k+1) t

theorem series_ok (d j k : ℕ) (l : List (List ℕ × List ℕ)) (h : series d j k l) :
    Band (Quad d j) k (k+l.length) := by
  induction l generalizing k with
  | nil =>
    intro i hi hi'
    simp at hi'
    omega
  | cons p t ih =>
    obtain ⟨a,b⟩ := p
    rw [series,Bool.and_eq_true] at h
    rw [List.length_cons, show k+(t.length+1)=k+1+t.length by omega]
    exact Band.join (Band.single (quad_pass h.1)) (ih _ h.2)

