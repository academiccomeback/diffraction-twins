import Diffraction.Family.GroupPass
import Diffraction.Enumeration.CounterProof

/-! Large affine spaces are checked by representing many solutions
simultaneously, one bit per possible choice of the free polynomial. -/

set_option autoImplicit false
namespace Diffraction.Family.Packed
open Polynomial
open Diffraction.Enumeration.Matrix (differ countAt ones differ_bit countAt_cons ones_bit)

def vary (j a : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => (a >>> (8*j)) &&& 1
  | n+1,b,c =>
    let x := vary j a n (b <<< 8) (c <<< 16)
    let s := 1 <<< n
    let y := if ((b ^^^ c) &&& mono j) == 0 then x else x ^^^ ones s
    x ||| (y <<< s)

def plates (n a b c : ℕ) : ℕ → List ℕ
  | 0 => []
  | j+1 => vary j a n b c :: plates n a b c j

def contrary (n i j : ℕ) (x y : List ℕ) :=
  let z := ones (1 <<< n)
  differ 7 x (List.replicate i z) ||| differ 7 y (List.replicate j z)

def screen (n a e b c : ℕ) :=
  let x := plates n a b c 84
  let y := plates n e b c 84
  let bad := contrary n 25 26 x y &&& contrary n 26 25 x y &&&
    contrary n 27 28 x y &&& contrary n 28 27 x y &&&
    contrary n 28 30 x y &&& contrary n 30 28 x y
  bad ^^^ ones (1 <<< n)

def visit (k : ℕ → ℕ → Bool) : ℕ → ℕ → Test
  | 0,t,_,_,a,b => if t == 0 then true else k a b
  | n+1,t,p,q,a,b =>
    if t == 0 then true else
    let i := 1 <<< n
    visit k n (t &&& ones i) (p <<< 8) (q <<< 8) a b &&
    visit k n (t >>> i) (p <<< 8) (q <<< 8) (a ^^^ p) (b ^^^ q)

def wideOffsets (k : ℕ → ℕ → Bool) (u v n p q a b : ℕ) :=
  let m := mul a b
  let e := mul (a ^^^ u) (b ^^^ v)
  let h := mul a q ^^^ mul b p
  let l := mul p q
  visit k n (screen n m e h l) p q a b

noncomputable def addr : ℕ → F → ℕ
  | 0,_ => 0
  | n+1,r => addr n r.divX + if r.coeff 0=0 then 0 else 1 <<< n

theorem twice_pow (n : ℕ) : (1:ℕ) <<< (n+1) = (1 <<< n) + (1 <<< n) := by
  simp [Nat.shiftLeft_eq,pow_succ,Nat.mul_two]

theorem addr_lt (n : ℕ) (r : F) : addr n r < 1 <<< n := by
  induction n generalizing r with
  | zero => simp [addr]
  | succ n ih =>
    rw [addr,twice_pow]
    have := ih r.divX
    split <;> omega

theorem vary_off {i n : ℕ} (j a b c : ℕ) (h : 1 <<< n ≤ i) :
    (vary j a n b c).testBit i = false := by
  induction n generalizing i b c with
  | zero =>
    have hi : 0 < i := h
    rw [vary,Nat.testBit_and,show (1:ℕ)=2^0 by rfl,Nat.testBit_two_pow]
    simp [ne_of_lt hi]
  | succ n ih =>
    rw [twice_pow] at h
    rw [vary,Nat.testBit_or,Nat.testBit_shiftLeft,ih _ _ (by omega)]
    have h₁ : 1 <<< n ≤ i-(1 <<< n) := by omega
    split <;> simp [Nat.testBit_xor,ih _ _ h₁,ones_bit,not_lt.mpr h₁]

private theorem and_bit (x i : ℕ) : x &&& mono i = 0 ↔ x.testBit (8*i) = false := by
  rw [mono,Nat.shiftLeft_eq,one_mul]
  constructor
  · intro h
    have e := congrArg (fun a : ℕ => a.testBit (8*i)) h
    simpa [Nat.testBit_and,Nat.testBit_two_pow] using e
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and,Nat.testBit_two_pow,Nat.zero_testBit]
    by_cases e : 8*i=j
    · simp [← e,h]
    · simp [e]

theorem vary_lo {i n : ℕ} (j a b c : ℕ) (h : i < 1 <<< n) :
    (vary j a (n+1) b c).testBit i = (vary j a n (b <<< 8) (c <<< 16)).testBit i := by
  rw [vary,Nat.testBit_or,Nat.testBit_shiftLeft]
  simp [not_le.mpr h]

theorem vary_hi {i n : ℕ} (j a b c : ℕ) (h : i < 1 <<< n) :
    (vary j a (n+1) b c).testBit (i+(1 <<< n)) =
      ((vary j a n (b <<< 8) (c <<< 16)).testBit i ^^ (b ^^^ c).testBit (8*j)) := by
  rw [vary,Nat.testBit_or,vary_off j a _ _ (by omega),Nat.testBit_shiftLeft,
    Nat.add_sub_cancel]
  simp only [beq_iff_eq,and_bit]
  cases e : (b ^^^ c).testBit (8*j) <;> simp [Nat.testBit_xor,ones_bit,h]

private theorem smaller {r : F} {n : ℕ} (h : r=0 ∨ r.natDegree < n+1) :
    r.divX=0 ∨ r.divX.natDegree < n := by
  have e : r.natDegree ≤ n := by
    rcases h with h|h
    · simp [h]
    · omega
  rcases n with _|n
  · left
    ext i
    rw [coeff_divX, coeff_eq_zero_of_natDegree_lt (by omega), coeff_zero]
  · right
    have hdiv := drop_le 1 r
    change r.divX.natDegree ≤ r.natDegree-1 at hdiv
    omega

private theorem dec0 {r : F} (h : r.coeff 0=0) : r=X*r.divX := by
  simpa [h] using (X_mul_divX_add r).symm

private theorem dec1 {r : F} (h : r.coeff 0≠0) : r=X*r.divX+1 := by
  simpa [(val_two _).resolve_left h] using (X_mul_divX_add r).symm

noncomputable def quad (a b c r : F) := a+b*r+c*(r*r)

theorem vary_ok {n : ℕ} {r : F} (h : r=0 ∨ r.natDegree < n) (j : ℕ) (a b c : F) :
    (vary j (code a) n (code b) (code c)).testBit (addr n r) =
    (code (quad a b c r)).testBit (8*j) := by
  induction n generalizing b c r with
  | zero =>
    have e := h.resolve_right (Nat.not_lt_zero _)
    rw [e,addr,vary,Nat.testBit_and,Nat.testBit_shiftRight]
    simp [quad]
  | succ n ih =>
    have e := ih (smaller h) (b*X) (c*X^2)
    rw [code_step,code_shift,show 8*2=16 by rfl] at e
    by_cases h₀ : r.coeff 0=0
    · rw [addr,if_pos h₀,Nat.add_zero (addr n r.divX),vary_lo _ _ _ _ (addr_lt _ _),e]
      congr 2
      conv_rhs => rw [dec0 h₀]
      unfold quad
      ring
    · rw [addr,if_neg h₀,vary_hi _ _ _ _ (addr_lt _ _),e,← code_add,
        ← Nat.testBit_xor,← code_add]
      congr 2
      conv_rhs => rw [dec1 h₀]
      have sq' (x : F) : (x+1)*(x+1)=x*x+1 := by
        rw [mul_add,add_mul,mul_one,one_mul,add_assoc,← add_assoc x,CharTwo.add_self_eq_zero,zero_add]
      unfold quad
      rw [sq']
      ring

private theorem plates_count {n : ℕ} {r : F} (h : r=0 ∨ r.natDegree < n) (l : ℕ) (a b c : F) :
    countAt (addr n r) (plates n (code a) (code b) (code c) l) =
    ∑ i ∈ Finset.range l, if (quad a b c r).coeff i ≠ 0 then 1 else 0 := by
  induction l with
  | zero => simp [plates,countAt]
  | succ j ih =>
    rw [plates,countAt_cons,vary_ok h,code_bit',ih,Finset.sum_range_succ,add_comm]
    rcases val_two ((quad a b c r).coeff j) with e|e <;> simp [e]

private theorem plates_ok {n : ℕ} {r : F} (h : r=0 ∨ r.natDegree < n) {f : F}
    (hf : f.natDegree < 84) {a b c : F} (he : quad a b c r=f) :
    countAt (addr n r) (plates n (code a) (code b) (code c) 84) = weight f := by
  have hs : f.support = (Finset.range 84).filter (fun i => f.coeff i ≠ 0) := by
    ext i
    rw [mem_support_iff, Finset.mem_filter, Finset.mem_range, and_iff_right_of_imp]
    intro h'
    exact (le_natDegree_of_ne_zero h').trans_lt hf
  rw [plates_count h, he,weight,hs, Finset.sum_boole,Nat.cast_id]

private theorem against {n i a b : ℕ} {u v : List ℕ} (hi : i < 1 <<< n)
    (h : matchPair (countAt i u) (countAt i v) a b) :
    (contrary n a b u v &&& contrary n b a u v).testBit i = false := by
  have rep (m : ℕ) : countAt i (List.replicate m (ones (1 <<< n))) = m := by
    induction m with
    | zero => simp [countAt]
    | succ m ih =>
      rw [List.replicate_succ,countAt_cons,ih,ones_bit]
      simp [hi,Nat.add_comm]
  have hbad {x y : ℕ} (e : countAt i u=x) (f : countAt i v=y) :
      (contrary n x y u v).testBit i = false := by
    rw [contrary,Nat.testBit_or,differ_bit (e.trans (rep _).symm),differ_bit (f.trans (rep _).symm)]
    rfl
  rw [Nat.testBit_and]
  simp only [matchPair, Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  rcases h with ⟨e,f⟩|⟨e,f⟩
  · rw [hbad e f,Bool.false_and]
  · rw [hbad e f,Bool.and_false]

theorem screen_ok {n : ℕ} {r : F} {a b c e : F} {w g : ℕ}
    (hr : r=0 ∨ r.natDegree < n)
    {A C : F} (ha : quad a b c r=A) (he : quad e b c r=C)
    (da : A.natDegree < 84) (dc : C.natDegree < 84)
    (hw : sizes 4 w g (weight A) (weight C)) :
    (screen n (code a) (code e) (code b) (code c)).testBit (addr n r) = true := by
  have h := addr_lt n r
  rw [← plates_ok hr da ha, ← plates_ok hr dc he] at hw
  unfold screen
  simp only [Nat.testBit_xor,ones_bit,decide_eq_true h,Bool.xor_true, Bool.not_eq_true']
  rw [show ∀ x y z a b c : ℕ, x &&& y &&& z &&& a &&& b &&& c =
      (x &&& y) &&& (z &&& a) &&& (b &&& c) by
        intros; simp only [Nat.and_assoc], Nat.testBit_and,Nat.testBit_and]
  simp only [sizes,show ((4:ℕ) == 2)=false by rfl, show ((4:ℕ) == 3)=false by rfl,
    Bool.false_eq_true,if_false] at hw
  split at hw
  · rcases Bool.or_eq_true_iff.mp hw with h₁|h₁ <;> simp [against h h₁]
  · simp [against h hw]

private theorem visit_ok {r x y p q : F} {n t : ℕ} {k : ℕ → ℕ → Bool}
    (hr : r=0 ∨ r.natDegree < n) (ht : t.testBit (addr n r) = true)
    (h : visit k n t (code p) (code q) (code x) (code y)) :
    k (code (x+p*r)) (code (y+q*r)) := by
  induction n generalizing r x y p q t with
  | zero =>
    have hn : t ≠ 0 := by intro e; simp [e] at ht
    rw [visit,if_neg (by simp [hn])] at h
    rw [hr.resolve_right (Nat.not_lt_zero _),mul_zero,mul_zero,add_zero,add_zero]
    exact h
  | succ n ih =>
    have hn : t ≠ 0 := by intro e; simp [e] at ht
    rw [visit,if_neg (by simp [hn])] at h
    simp only [Bool.and_eq_true, ← code_step, ← code_add] at h
    have hi := addr_lt n r.divX
    by_cases h₀ : r.coeff 0=0
    · simp only [addr, if_pos h₀, Nat.add_zero] at ht
      have hm : (t &&& ones (1 <<< n)).testBit (addr n r.divX) = true := by
        simp [Nat.testBit_and,ones_bit,hi,ht]
      simpa only [mul_assoc, ← dec0 h₀] using ih (smaller hr) hm h.1
    · rw [addr,if_neg h₀,add_comm] at ht
      have hm : (t >>> (1 <<< n)).testBit (addr n r.divX) = true := by
        rwa [Nat.testBit_shiftRight]
      have e (x p : F) : x+p+p*X*r.divX=x+p*r := by
        conv_rhs => rw [dec1 h₀]
        ring
      simpa only [e] using ih (smaller hr) hm h.2

private theorem expand_quad (x y p q r : F) :
    quad (x*y) (x*q+y*p) (p*q) r = (x+p*r)*(y+q*r) := by
  unfold quad
  ring

theorem wideOffsets_ok {n w g : ℕ} {k : ℕ → ℕ → Bool} {x y u v p q r G : F}
    (hr : r=0 ∨ r.natDegree < n) (hu : u=p*G) (hv : v=q*G)
    (dx : x.natDegree ≤ 84) (dy : y.natDegree ≤ 84) (du : u.natDegree ≤ 84)
    (dv : v.natDegree ≤ 84) (dp : p.natDegree ≤ 84) (dq : q.natDegree ≤ 84)
    (da : ((x+p*r)*(y+q*r)).natDegree < 84)
    (dc : ((x+p*r+u)*(y+q*r+v)).natDegree < 84)
    (hw : sizes 4 w g (weight ((x+p*r)*(y+q*r))) (weight ((x+p*r+u)*(y+q*r+v))))
    (h : wideOffsets k (code u) (code v) n (code p) (code q) (code x) (code y)) :
    k (code (x+p*r)) (code (y+q*r)) := by
  have dx' := natDegree_add_le x u
  have dy' := natDegree_add_le y v
  have hq : quad ((x+u)*(y+v)) (x*q+y*p) (p*q) r = (x+p*r+u)*(y+q*r+v) := by
    have e : (x+u)*q+(y+v)*p=x*q+y*p := by
      rw [add_mul,add_mul,add_add_add_comm,hu,hv,show p*G*q=q*G*p by ring,
        CharTwo.add_self_eq_zero,add_zero]
    rw [← e,expand_quad,add_right_comm x,add_right_comm y]
  have ht := screen_ok hr (expand_quad x y p q r) hq da dc hw
  rw [code_mul _ _ (by omega), code_mul _ _ (by omega), code_add _ _, code_add y v,
    code_add,code_mul _ _ (by omega),code_mul _ _ (by omega),code_mul _ _ (by omega)] at ht
  exact visit_ok hr ht h

