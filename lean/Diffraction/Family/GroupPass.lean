import Diffraction.Family.Sparse

/-! In the four-term pass the self-reciprocal prime block can be assigned
last. Its contribution to the parity product is independent of the split.
This is checked explicitly once per factorization. -/
set_option autoImplicit false
namespace Diffraction.Family.Packed
open Polynomial

def candidate (d p : ℕ) :=
  ((d < 75) && (wt p == 44)) || ((d < 82) && (wt p == 48))

def excludes (d f w p : ℕ) :=
  let z := mul p (mask w)
  let q := quo z f
  let r := z ^^^ mul q f
  bounded 84 q && (0 < r) && (r < mono d)

def branchesAfter (k : Test) (b : List ℕ) (i j u v : ℕ) :=
  allSplits (fun i' j' u' v' => k (i+i') (j+j') (mul u u') (mul v v')) (product b) b

def block (k : Test) (d j l : ℕ) (b : List ℕ) : Test := fun x y u v =>
  let p := mul (mul u v) (product b)
  if candidate d p then
    if j+l == d then excludes d (target 4 d j l) (if wt p == 44 then 75 else 82) p
    else branchesAfter k b x y u v
  else true

def pass (k : Test) (d j l : ℕ) (a b : List ℕ) :=
  (d < 82) && (total a+total b == d) &&
    (mul (product a) (product b) == target 4 d j l) &&
    allSplits (fun _ _ u v => mul u v == product b) (product b) b &&
    allSplits (block k d j l b) (product a) a

theorem split_left {x y u z : F} (hx : x ≠ 0) (h : u*z=x*y) :
    ∃ a b c d : F, a*b=x ∧ c*d=y ∧ u=a*c ∧ z=b*d := by
  obtain ⟨a,b,⟨c,e⟩,⟨d,h'⟩,h''⟩ := exists_dvd_and_dvd_of_dvd_mul (show x ∣ u*z from ⟨y,h⟩)
  refine ⟨a,b,c,d,h''.symm,?_,e,h'⟩
  rw [e,h',mul_mul_mul_comm,← h'',mul_right_inj' hx] at h
  exact h

theorem passed {k : Test} {d j l : ℕ} {a b : List ℕ} (h : pass k d j l a b)
    {u z : F} (hf : code (u*z) = target 4 d j l)
    (he : candidate d (code (u*reflect z.natDegree z))) :
    (if j+l == d then
      excludes d (target 4 d j l) (if wt (code (u*reflect z.natDegree z)) == 44 then 75 else 82)
        (code (u*reflect z.natDegree z))
     else k u.natDegree z.natDegree (code u) (code (reflect z.natDegree z))) := by
  simp only [pass, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hd,ht⟩,hm⟩,hb⟩,ha⟩ := h
  have hv₁ : a.all validates := by
    simp only [allSplits, Bool.and_eq_true] at ha
    exact ha.1.1.2
  have hv₂ : b.all validates := by
    simp only [allSplits, Bool.and_eq_true] at hb
    exact hb.1.1.2
  obtain ⟨ca,da,na⟩ := product_ok hv₁ (by omega)
  obtain ⟨cb,db,nb⟩ := product_ok hv₂ (by omega)
  rw [← ca,← cb,← code_mul _ _ (by omega)] at hm
  obtain ⟨r,s,x,y,hrs,hxy,hu,hz⟩ := split_left na (code_inj (hf.trans hm.symm))
  have n₁ : r*s ≠ 0 := by rw [hrs]; exact na
  have n₂ : x*y ≠ 0 := by rw [hxy]; exact nb
  obtain ⟨nr,ns⟩ := mul_ne_zero_iff.mp n₁
  obtain ⟨nx,ny⟩ := mul_ne_zero_iff.mp n₂
  rw [← hrs,natDegree_mul nr ns] at da
  rw [← hxy,natDegree_mul nx ny] at db
  have ha' := ca.symm.trans (congrArg code hrs.symm)
  have hb' := cb.symm.trans (congrArg code hxy.symm)
  rw [ha'] at ha
  rw [hb'] at hb
  have h₁ := allSplits_ok ha
  have h₂ := allSplits_ok hb
  rw [← hb'] at h₂
  change (mul (code x) (code (reflect y.natDegree y)) == product b) = true at h₂
  have hss := reflect_le (le_refl s.natDegree) (p := s)
  have hyy := reflect_le (le_refl y.natDegree) (p := y)
  rw [beq_iff_eq,← code_mul _ _ (by omega)] at h₂
  have hc : mul (mul (code r) (code (reflect s.natDegree s))) (product b) =
      code (u*reflect z.natDegree z) := by
    have d₁ := natDegree_mul_le (p := r) (q := reflect s.natDegree s)
    have d₂ := natDegree_mul_le (p := x) (q := reflect y.natDegree y)
    rw [← h₂,← code_mul _ _ (by omega),← code_mul _ _ (by omega),hu,hz,natDegree_mul ns ny,
      reflect_mul _ _ le_rfl le_rfl,mul_mul_mul_comm]
  simp only [block, hc, if_pos he] at h₁
  split at h₁
  · rename_i eq
    rw [if_pos eq]
    exact h₁
  · rename_i ne
    rw [if_neg ne]
    unfold branchesAfter at h₁
    rw [hb'] at h₁
    have h₃ := allSplits_ok h₁
    rw [hu,hz,natDegree_mul nr nx,natDegree_mul ns ny,reflect_mul _ _ le_rfl le_rfl,
      code_mul _ _ (by omega),code_mul _ _ (by omega)]
    exact h₃

noncomputable def four (d j k : ℕ) : F := X^d+1+X^j+X^k

def Quad (d j k : ℕ) : Prop :=
  ∀ {s : State} {w g : ℕ} {u v : F}, s.Fits w g 4 → Aligned s u v →
    d=u.natDegree+v.natDegree → 0 < j → j < k → k < d →
    sparse u v = four d j k → matchRows w g s.rows

def Slice (d j : ℕ) := Band (Quad d j) (j+1) (d-j+1)
def Group (d : ℕ) := Band (Slice d) 1 ((d-1)/2+1)

theorem selfDvd {s : State} {u v : F} {w g j k : ℕ} (hf : s.Fits w g 4)
    (ha : Aligned s u v) (hs : sparse u v=four (u.natDegree+v.natDegree) j k)
    (he : j+k=u.natDegree+v.natDegree) : sparse u v ∣ u*v*bar w := by
  have hsym : sparse u v = reflect u.natDegree u * v := by
    have e := ha.sparse_reversed
    rw [sparse, refl_deg ha.hv, reflect_reflect, hs, four,
      reflect_add, reflect_add, reflect_add, reflect_one, reflect_monomial, revAt_le le_rfl,
      Nat.sub_self, pow_zero, reflect_monomial, reflect_monomial,
      revAt_le (by omega), revAt_le (by omega), show u.natDegree+v.natDegree-j=k by omega,
      show u.natDegree+v.natDegree-k=j by omega] at e
    rw [hs,e,four]
    ring
  have hJ := congrArg (reflect (s.d+s.e)) hf.full
  rw [reflect_add, reflect_mul _ _ hf.hx hf.hv, reflect_mul _ _ hf.hu hf.hy, bar_reflect hf.width] at hJ
  rw [← hJ, mul_add]
  have both : reflect u.natDegree u ∣ reflect s.d s.u ∧ reflect v.natDegree v ∣ reflect s.e s.v := by
    cases ha.shift with
    | left i r a b d e hi =>
      rw [a,b,d,e,refl_shift _ hi]
      exact ⟨dvd_mul_right _ _,dvd_refl _⟩
    | right i r a b d e hi =>
      rw [a,b,d,e,refl_shift _ hi]
      exact ⟨dvd_refl _,dvd_mul_right _ _⟩
  obtain ⟨⟨a,h₁⟩,⟨b,h₂⟩⟩ := both
  apply dvd_add
  · refine ⟨v * reflect s.d s.x * b, ?_⟩
    rw [h₂,sparse]
    ring
  · refine ⟨u * reflect s.e s.y * a, ?_⟩
    rw [h₁,hsym]
    ring

theorem excludes_ok {f p : F} {d w : ℕ} (hd : 0 < d) (hu : d < 82)
    (hw : 0 < w) (hw' : w ≤ 82) (hf : f.natDegree = d) (hp : p.natDegree ≤ d)
    (he : f ∣ p*bar w) (h : excludes d (code f) w (code p)) : False := by
  have hb : (bar w).natDegree ≤ w-1 := natDegree_le_iff_coeff_eq_zero.mpr
    (fun i hi => by rw [bar_coeff,if_neg (by omega)])
  have hc : mono d ≤ code f := by
    rw [← not_lt,code_lt_iff hd,hf]
    exact lt_irrefl _
  simp only [excludes, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hq,h₁⟩,h₂⟩ := h
  obtain ⟨cq,dq⟩ := bounded_ok hq
  have ct := show mul (code p) (mask w) = code (p*bar w) by
    rw [← code_bar,← code_mul _ _ (by omega)]
  rw [ct] at dq
  rw [← cq, ct, ← code_mul _ _ (by omega), ← code_add] at h₁ h₂
  have ne : p*bar w + unpack (quo (code (p*bar w)) (code f))*f ≠ 0 := by
    intro e
    simp [e] at h₁
  exact larger ne h₂ hc (dvd_add he (dvd_mul_left _ _))

theorem quad_pass {d j k : ℕ} {a b : List ℕ} (h : pass (testFactors 4) d j k a b) :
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
  · exact ha.filtered hf (by omega) h'

def series (d j : ℕ) : ℕ → List (List ℕ × List ℕ) → Bool
  | _, [] => true
  | k, (a,b)::t => pass (testFactors 4) d j k a b && series d j (k+1) t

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

