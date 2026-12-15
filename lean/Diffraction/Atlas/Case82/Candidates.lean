import Diffraction.Atlas.Case82.Query
import Diffraction.Atlas.Numbers

/-!
# Complete candidate lists for prescribed x-slice populations

At each bit a candidate must pay for disagreeing with the source.
The recursion records the number of edits left after the first slice,
so the two slices always share a single budget.
-/

set_option autoImplicit false
namespace Diffraction.Atlas.Case82

variable {n w k x y : ℕ}

theorem mass_step (n x : ℕ) :
    mass (n+1) x = mass n x + if x.testBit n then 1 else 0 := by
  rw [mass,mass,total]
  have h := Nat.and_le_right (n := x >>> n) (m := 1)
  split
  · rw [Enumeration.Grid.bit_iff.mpr (by assumption)]
  have h' : (x >>> n) &&& 1 ≠ 1 := mt Enumeration.Grid.bit_iff.mp (by assumption)
  omega

theorem mass_congr (h : ∀ i < n, x.testBit i = y.testBit i) :
    mass n x = mass n y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [mass_step,mass_step,h n (by omega),ih (fun i hi => h i (by omega))]

theorem mass_le (n x : ℕ) : mass n x ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [mass_step]; split <;> omega

theorem mass_triangle (n x y : ℕ) : mass n x ≤ mass n y + mass n (x ^^^ y) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [mass_step,mass_step,mass_step,Nat.testBit_xor]
    cases x.testBit n <;> cases y.testBit n <;> simp <;> omega

theorem mass_drop (n x : ℕ) : mass n (x % 2^n) = mass n x :=
  mass_congr fun i hi => by simp [hi]

theorem mass_xor_drop (n x y : ℕ) : mass n (x ^^^ (y % 2^n)) = mass n (x ^^^ y) :=
  mass_congr fun i hi => by simp [hi]

def choose (a : ℕ) : ℕ → ℕ → ℕ → List Duo
  | 0,w,k => if w == 0 then [⟨0,k⟩] else []
  | n+1,w,k =>
    if n+1 < w then []
    else
      let t := if a.testBit n then 1 else 0
      (if t ≤ k then choose a n w (k-t) else []) ++
      (if 0 < w ∧ 1-t ≤ k then
        (choose a n (w-1) (k-(1-t))).map (fun r => ⟨2^n+r.a,r.b⟩)
       else [])

theorem choose_bound (a : ℕ) {p : Duo} (h : p ∈ choose a n w k) : p.a < 2^n := by
  induction n generalizing w k p with
  | zero =>
    rw [choose] at h
    split at h
    · simp only [List.mem_singleton] at h
      subst p
      exact Nat.two_pow_pos 0
    contradiction
  | succ n ih =>
    rw [choose] at h
    split at h
    · contradiction
    simp only [List.mem_append] at h
    generalize (if a.testBit n then 1 else 0) = t at h
    rcases h with h | h
    · split at h
      · exact (ih h).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      contradiction
    split at h
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
      have := ih hr
      rw [pow_succ]
      dsimp only
      omega
    contradiction

theorem choose_mem (a : ℕ) (h : x < 2^n) (hw : mass n x = w)
    (hk : mass n (a ^^^ x) ≤ k) : (⟨x,k - mass n (a ^^^ x)⟩ : Duo) ∈ choose a n w k := by
  subst w
  induction n generalizing k x with
  | zero =>
    have hx : x = 0 := by simpa using h
    simp [hx,choose,mass,total]
  | succ n ih =>
    rw [choose,if_neg (not_lt.mpr (mass_le _ _))]
    have ht := Nat.mod_lt x (Nat.two_pow_pos n)
    rw [mass_step,Nat.testBit_xor] at hk
    rw [mass_step n x,mass_step n (a ^^^ x),Nat.testBit_xor]
    let t := if a.testBit n then 1 else 0
    by_cases l : x < 2^n
    · rw [Nat.testBit_lt_two_pow l] at hk ⊢
      simp only [Bool.xor_false,Bool.false_eq_true,if_false,Nat.add_zero] at hk ⊢
      have he : t ≤ k := by unfold t; omega
      apply List.mem_append.mpr
      left
      rw [if_pos he,show k-(mass n (a ^^^ x)+t) = k-t-mass n (a ^^^ x) by omega]
      exact ih l (by omega)
    have e := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (not_lt.mp l) h
    rw [e] at hk ⊢
    have ha : (if (a.testBit n ^^ true) then 1 else 0) = 1-t := by
      unfold t
      cases a.testBit n <;> decide
    rw [ha] at hk ⊢
    have hk' : 1-t ≤ k := by omega
    apply List.mem_append.mpr
    right
    rw [if_pos (rfl : true = true)]
    rw [if_pos (show 0 < mass n x + 1 ∧ 1-t ≤ k from ⟨by omega,hk'⟩),Nat.add_sub_cancel]
    have ht' : mass n (a ^^^ (x % 2^n)) ≤ k-(1-t) := by rw [mass_xor_drop]; omega
    have hm := ih ht ht'
    rw [mass_drop,mass_xor_drop] at hm
    refine List.mem_map.mpr ⟨_,hm,?_⟩
    have hi : 2^n+(x%2^n)=x := by
      rw [Nat.mod_eq_sub_mod (not_lt.mp l),Nat.mod_eq_of_lt (by rw [pow_succ] at h; omega)]
      omega
    dsimp only
    rw [hi,show k-(mass n (a ^^^ x)+(1-t)) = k-(1-t)-mass n (a ^^^ x) by omega]

def cost (c p : Duo) := mass 12 (c.a ^^^ p.a) + mass 12 (c.b ^^^ p.b)

def pops (p : Duo) : Duo := ⟨mass 12 p.a,mass 12 p.b⟩

def candidates (c w : Duo) (k : ℕ) : List Duo :=
  (choose c.a 12 w.a k).flatMap fun r =>
    (choose c.b 12 w.b r.b).map fun s => ⟨r.a,s.a⟩

theorem candidates_small {p c w : Duo} (h : p ∈ candidates c w k) : p.Small := by
  obtain ⟨r,hr,hs⟩ := List.mem_flatMap.mp h
  obtain ⟨s,hs',rfl⟩ := List.mem_map.mp hs
  exact ⟨choose_bound c.a hr,choose_bound c.b hs'⟩

theorem candidates_complete {p c w : Duo} (h : p.Small) (hw : pops p = w)
    (hk : cost c p ≤ k) : p ∈ candidates c w k := by
  subst w
  have ha : mass 12 (c.a ^^^ p.a) ≤ k := by unfold cost at hk; omega
  have hb : mass 12 (c.b ^^^ p.b) ≤ k - mass 12 (c.a ^^^ p.a) := by
    unfold cost at hk
    omega
  exact List.mem_flatMap.mpr ⟨_,choose_mem c.a h.1 rfl ha,
    List.mem_map.mpr ⟨_,choose_mem c.b h.2 rfl hb,rfl⟩⟩

end Diffraction.Atlas.Case82

