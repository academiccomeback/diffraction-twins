import Diffraction.Family.Frobenius

/-! Factor certificates and enumeration of all products in two factors over
the binary field. Enumeration groups repeated primes to avoid expanding
the same split exponentially many times. -/

set_option autoImplicit false
namespace Diffraction.Family.Packed
open Polynomial


def flip : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, n => ((n &&& 1) <<< (8*k)) ^^^ flip k (n >>> 8)

theorem flip_bit (k n i : ℕ) :
    (flip k n).testBit i =
      (decide (i%8 = 0 ∧ i/8 < k) && n.testBit (8*(k-1-i/8))) := by
  induction k generalizing n with
  | zero => simp [flip]
  | succ k ih =>
    rw [flip, Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_and,
      show (1 : ℕ) = 2^0 by rfl, Nat.testBit_two_pow, ih, Nat.testBit_shiftRight]
    rcases lt_trichotomy i (8*k) with hi | hi | hi
    · simp [show ¬i ≥ 8*k by omega, show i/8 < k by omega, show i/8 < k+1 by omega,
        show 8+8*(k-1-i/8)=8*(k-i/8) by omega]
    · subst i
      simp
    · have h : ¬(i%8 = 0 ∧ i/8 < k+1) := by omega
      have h' : ¬(i%8 = 0 ∧ i/8 < k) := by omega
      simp only [show ¬0 = i-8*k by omega, h', decide_false]
      have no : i%8 = 0 → ¬(i/8 ≤ k) := by omega
      simp
      intro h0 h1
      exact (no h0 h1).elim

theorem code_reflect {p : F} {d : ℕ} (h : p.natDegree ≤ d) :
    code (reflect d p) = flip (d+1) (code p) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [code_bit, coeff_reflect, flip_bit, code_bit']
  by_cases hi : i/8 ≤ d
  · simp [revAt_le hi, show i/8 < d+1 by omega]
  · have lo : d < i/8 := by omega
    simp [revAt_eq_self_of_lt lo, coeff_eq_zero_of_natDegree_lt (h.trans_lt lo),
      show ¬i/8 < d+1 by omega]

/-- Spreads a sequence of bits out to one per byte. Used for compact input
only. The certificate test is applied directly to the expanded numbers. -/
def spread (x : ℕ) :=
  let x := (x ||| (x <<< 448)) &&& 247330401473104534047094713089704592935557324103005993786583690272304831728808305726594637031169498012795797127849235911661333176120265159113792272289946616416917196852166655
  let x := (x ||| (x <<< 224)) &&& 6668014431327336181779142855572278308682255767059022143279561200624985199791638704931612059646445914210082239185740836025744513615030882314200249620475416549087222908109440429181633187839822866465000095143012950764594495412865259510228320255
  let x := (x ||| (x <<< 112)) &&& 34621782097975821919700587804503915808314403784956150912720893436839464309014022690333553447572265233170703293659385393627163986997745271581588071803014217670231769433367750777131721969969777723241085413709756589046559573844492985562614015657409305560168337426067815420461055
  let x := (x ||| (x <<< 56)) &&& 2485055072906999765624827614347767657100587414339649769121144896745136668881687131543473458862386237537962877432303504084661097284918452743228997012702610533536266945343120816512112830775839304089927657315538894698055219051718667856130021666016166285734082934193171534693836597789193351987455
  let x := (x ||| (x <<< 28)) &&& 627837074669383218573252904405070004247137222592857918165230456630517866861315517186173861153024924329907314974809581260125019539227073284941675314804023872239175781982987667696438953679783820517263390309768374274098462078076648828616679060908287674737755520037969107189489946762725173340937010544655
  let x := (x ||| (x <<< 14)) &&& 8229311672521473599127055119199014573668926431413625876558941687238849888098007009966055267677158893161827140300819105408962681108464940375044515021262262502987772644763812555564303941462398449047978162146257988960318181842181866856210259122949289867857656703345676275575520528197743937048997772013010947
  let x := (x ||| (x <<< 7)) &&& 704977699946006238325217721878048915144304697624433950091882671206794807080395933853758734597676611847529858352436836696701136348291829892128813453488133821089285856568099942260008704318612133801776795890529434387600590911146913260682012198199322498679805924253279600940969591915606730607197475802447937793
  x

def deg (a : ℕ) := a % 128
def reps (a : ℕ) := (a >>> 7) % 128
def key (a i : ℕ) := spread ((a >>> (14 + i*(deg a+1))) % (1 <<< (deg a+1)))
def validates (a : ℕ) := primeTest (deg a) (key a 0) (key a 1) (key a 2)
noncomputable def atom (a : ℕ) := unpack (key a 0)

def total : List ℕ → ℕ
  | [] => 0
  | a::s => reps a * deg a + total s

def times (x t : ℕ) : ℕ → ℕ
  | 0 => t
  | n+1 => mul x (times x t n)

def product : List ℕ → ℕ
  | [] => 1
  | a::s => times (key a 0) (product s) (reps a)

noncomputable def poly : List ℕ → F
  | [] => 1
  | a::s => (atom a)^reps a * poly s

theorem code_times {p q : F} {n : ℕ} (h : n*p.natDegree + q.natDegree < 255) :
    code (p^n * q) = times (code p) (code q) n := by
  induction n with
  | zero => simp [times]
  | succ n ih =>
    rw [Nat.succ_mul] at h
    have hdeg := natDegree_mul_le (p := p^n) (q := q)
    rw [natDegree_pow] at hdeg
    rw [times, pow_succ', mul_assoc, code_mul p _ (by omega), ih (by omega)]

theorem atom_ok {a : ℕ} (h : validates a) :
    code (atom a) = key a 0 ∧ (atom a).natDegree = deg a ∧ Irreducible (atom a) :=
  primeTest_ok h

theorem product_ok {s : List ℕ} (h : s.all validates) (hs : total s < 255) :
    code (poly s) = product s ∧ (poly s).natDegree = total s ∧ poly s ≠ 0 := by
  induction s with
  | nil => simp [poly, total, product]
  | cons a s ih =>
    rw [total] at hs
    rw [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨c,d,i⟩ := atom_ok h.1
    obtain ⟨cs,ds,js⟩ := ih h.2 (by omega)
    have ja := pow_ne_zero (reps a) i.ne_zero
    rw [poly, total, product, code_times (by rwa [d, ds]), c, cs, natDegree_mul ja js,
      natDegree_pow, d, ds]
    exact ⟨rfl, rfl, mul_ne_zero ja js⟩

abbrev Test := ℕ → ℕ → ℕ → ℕ → Bool

def place (d p r : ℕ) (k : Test) : ℕ → Test
  | 0, i, j, u, v => k i j u v
  | n+1, i, j, u, v => place d p r k n (i+d) j (mul p u) v &&
    k i (j+(n+1)*d) u (times r v (n+1))

def branches (k : Test) : List ℕ → Test
  | [], i, j, u, v => k i j u v
  | a::s, i, j, u, v =>
    place (deg a) (key a 0) (flip (deg a+1) (key a 0)) (branches k s) (reps a) i j u v

private theorem times_succ (x a n : ℕ) : times x (mul x a) n = times x a (n+1) := by
  induction n with
  | zero => simp [times]
  | succ n ih =>
    rw [times, ih]
    rfl

private theorem place_ok {p u v s : F} (hp : Prime p)
    {n i j d x y a b : ℕ} {k : Test} (h : place d x y k n i j a b)
    (he : u*v=p^n*s) :
    ∃ l r : ℕ, ∃ u' v' : F, l+r=n ∧ u=p^l*u' ∧ v=p^r*v' ∧ u'*v'=s ∧
      k (i+l*d) (j+r*d) (times x a l) (times y b r) := by
  induction n generalizing i a u with
  | zero =>
    refine ⟨0,0,u,v,by simp,by simp,by simp,by simpa using he,?_⟩
    simpa [place, times] using h
  | succ n ih =>
    rw [place, Bool.and_eq_true] at h
    by_cases hu : p ∣ u
    · obtain ⟨u₁,rfl⟩ := hu
      rw [mul_assoc, pow_succ', mul_assoc, mul_right_inj' hp.ne_zero] at he
      obtain ⟨l,r,u',v',hl,hu',hv',hs,hk⟩ := ih h.1 he
      refine ⟨l+1,r,u',v',by omega,?_,hv',hs,?_⟩
      · rw [hu', pow_succ', mul_assoc]
      · rw [times_succ, show i+d+l*d=i+(l+1)*d by ring] at hk
        exact hk
    · have hd : p^(n+1) ∣ u*v := ⟨s,he⟩
      obtain ⟨v',hv⟩ := hp.pow_dvd_of_dvd_mul_left (n+1) hu hd
      refine ⟨0,n+1,u,v',by simp,by simp,hv,?_,by simpa [times] using h.2⟩
      rw [hv, mul_left_comm, mul_right_inj' (pow_ne_zero _ hp.ne_zero)] at he
      exact he

private theorem reflect_pow (p : F) (d n : ℕ) (hd : p.natDegree ≤ d) :
    reflect (n*d) (p^n) = (reflect d p)^n := by
  induction n with
  | zero => simp [reflect_one]
  | succ n ih =>
    have hn : (p^n).natDegree ≤ n*d := by rw [natDegree_pow]; exact Nat.mul_le_mul_left _ hd
    rw [Nat.succ_mul, pow_succ, pow_succ, reflect_mul _ _ hn hd, ih]

theorem reflect_le {p : F} {d : ℕ} (h : p.natDegree ≤ d) : (reflect d p).natDegree ≤ d :=
  natDegree_reflect_le.trans (max_le le_rfl h)

private theorem unit_one {p : F} (h : IsUnit p) : p = 1 := by
  have e := eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit h)
  rcases val_two (p.coeff 0) with f | f
  · exact (h.ne_zero (by simpa [f] using e)).elim
  · simpa [f] using e

private theorem branches_ok {s : List ℕ} (h : s.all validates)
    {i j : ℕ} {a b : F} (ha : a.natDegree ≤ i) (hb : b.natDegree ≤ j)
    (hs : i+j+total s < 255) {k : Test} (ht : branches k s i j (code a) (code b))
    {u v : F} (he : u*v=poly s) :
    k (i+u.natDegree) (j+v.natDegree) (code (u*a)) (code (reflect v.natDegree v*b)) := by
  induction s generalizing i j a b u v with
  | nil =>
    rw [poly] at he
    have hu := unit_one (isUnit_iff_dvd_one.mpr (show u ∣ 1 from ⟨v, he.symm⟩))
    have hv := unit_one (isUnit_iff_dvd_one.mpr (show v ∣ 1 from ⟨u, by rw [mul_comm, he]⟩))
    simpa [hu, hv, reflect_one] using (show k i j (code a) (code b) from ht)
  | cons t s ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [total] at hs
    rw [branches] at ht
    rw [poly] at he
    obtain ⟨cp,dp,hp⟩ := atom_ok h.1
    obtain ⟨l,r,u',v',hl,hu,hv,hv',hk⟩ := place_ok hp.prime ht he
    have hc := (product_ok h.2 (by omega)).2.2
    have hn : u'*v' ≠ 0 := by rwa [hv']
    obtain ⟨nu,nv⟩ := mul_ne_zero_iff.mp hn
    have hr := reflect_le dp.le
    have dl : l*deg t+r*deg t = reps t*deg t := by rw [← add_mul, hl]
    have la : ((atom t)^l*a).natDegree ≤ i+l*deg t := by
      refine natDegree_mul_le.trans ?_
      rw [natDegree_pow, dp]
      omega
    have rb : ((reflect (deg t) (atom t))^r*b).natDegree ≤ j+r*deg t := by
      refine natDegree_mul_le.trans ?_
      rw [natDegree_pow]
      have := Nat.mul_le_mul_left r hr
      omega
    have kc : code ((atom t)^l*a) = times (key t 0) (code a) l := by
      rw [code_times (by rw [dp]; omega), cp]
    have kr : code ((reflect (deg t) (atom t))^r*b) =
        times (flip (deg t+1) (key t 0)) (code b) r := by
      rw [code_times (by have := Nat.mul_le_mul_left r hr; omega), code_reflect dp.le, cp]
    rw [← kc, ← kr] at hk
    have e := ih h.2 la rb (by omega) hk hv'
    rw [hu, hv, natDegree_mul (pow_ne_zero _ hp.ne_zero) nu,
      natDegree_mul (pow_ne_zero _ hp.ne_zero) nv, natDegree_pow, natDegree_pow, dp,
      reflect_mul _ _ (by rw [natDegree_pow, dp]) le_rfl,
      reflect_pow _ _ _ dp.le, ← add_assoc, ← add_assoc, mul_right_comm,
      mul_comm ((atom t)^l*a), mul_right_comm _ (reflect v'.natDegree v'),
      mul_comm ((reflect (deg t) (atom t))^r*b)]
    exact e

def allSplits (k : Test) (target : ℕ) (s : List ℕ) :=
  (total s < 255) && s.all validates && (product s == target) && branches k s 0 0 1 1

theorem allSplits_ok {k : Test} {s : List ℕ} {u v : F}
    (h : allSplits k (code (u*v)) s) :
    k u.natDegree v.natDegree (code u) (code (reflect v.natDegree v)) := by
  simp only [allSplits, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hs,hv⟩,hp⟩,ht⟩ := h
  have he := code_inj ((product_ok hv hs).1.trans hp)
  rw [← code_one] at ht
  simpa using branches_ok hv (i := 0) (j := 0) (by simp) (by simp) (by simpa)
    ht he.symm

