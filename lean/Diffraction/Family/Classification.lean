import Diffraction.Family.GroupPass
import Diffraction.Family.Minimum

/-! Classification at the minimum. From a normalized code representative
we recover equality of the actual sites, using a common horizontal and
vertical reflection for the two boards. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Family
open Packed General Three Polynomial Finset

namespace Packed.Aligned
variable {s : Packed.State} {w g : ℕ} {u v : F} (h : Aligned s u v)
include h

private theorem oriented (hs : s.Fits w g 4) (all : Band Packed.Group 43 82)
    {j k : ℕ} (hj : 0 < j) (hjk : j < k) (hk : k < u.natDegree+v.natDegree)
    (hsum : j+k ≤ u.natDegree+v.natDegree)
    (he : sparse u v=four (u.natDegree+v.natDegree) j k) : matchRows w g s.rows := by
  have hw := h.first_weight
  rw [hs.oddP] at hw
  have h₁ := hs.profile.cases
  have hd := h.degrees.trans hs.bound
  have gp := all (u.natDegree+v.natDegree) (by omega) (by omega)
  exact gp j hj (by omega) k hjk (by omega) hs h rfl hj hjk hk he

omit h in
private theorem endpoints {f : F} {d : ℕ} (hd : 0 < d) (he : f.natDegree=d)
    (hf : Packed.weight f=4) (hl : f.coeff 0 ≠ 0) (hh : f.coeff d ≠ 0) :
    ∃ j k, 0 < j ∧ j < k ∧ k < d ∧ f = four d j k := by
  have h₀ := mem_support_iff.mpr hl
  have h₁ := mem_support_iff.mpr hh
  have h₂ : 0 ∈ f.support.erase d := mem_erase.mpr ⟨by omega,h₀⟩
  have val : f = ∑ i ∈ f.support, X^i := by
    refine (as_sum_support_C_mul_X_pow f).trans (sum_congr rfl ?_)
    intro i hi
    rw [(val_two _).resolve_left (mem_support_iff.mp hi),map_one,one_mul]
  let l := (f.support.erase d).erase 0
  have hl' : l.card=2 := by
    have e₁ := card_erase_add_one h₁
    have e₂ := card_erase_add_one h₂
    unfold l
    unfold Packed.weight at hf
    omega
  have bound (i : ℕ) (hi : i ∈ l) : 0 < i ∧ i < d := by
    obtain ⟨hne,hi'⟩ := mem_erase.mp hi
    obtain ⟨hne',hi''⟩ := mem_erase.mp hi'
    have := le_natDegree_of_ne_zero (mem_support_iff.mp hi'')
    omega
  obtain ⟨j,k,hjk,e⟩ : ∃ j k : ℕ, j<k ∧ l={j,k} := by
    obtain ⟨j,k,hjk,e⟩ := card_eq_two.mp hl'
    rcases lt_or_gt_of_ne hjk with h'|h'
    · exact ⟨j,k,h',e⟩
    · exact ⟨k,j,h',e.trans (pair_comm _ _)⟩
  refine ⟨j,k,(bound j (by simp [e])).1,hjk,(bound k (by simp [e])).2,?_⟩
  rw [← add_sum_erase _ (fun i => (X:F)^i) h₁, ← add_sum_erase _ (fun i => (X:F)^i) h₂] at val
  unfold l at e
  rw [pow_zero,e,sum_insert (by simp [ne_of_lt hjk]),sum_singleton,← add_assoc,← add_assoc] at val
  exact val

theorem large (hs : s.Fits w g 4) (all : Band Packed.Group 43 82) : matchRows w g s.rows := by
  have hw := h.first_weight
  rw [hs.oddP] at hw
  obtain ⟨j,k,hj,hjk,hk,e⟩ := endpoints (by omega) h.sparse_degree
    (h.weights.2.symm.trans hs.oddT) h.sparse_low h.sparse_high
  by_cases hl : j+k ≤ u.natDegree+v.natDegree
  · exact h.oriented hs all hj hjk hk hl e
  · apply hs.fromRev
    apply h.reversed.oriented hs.reversed all (j := u.natDegree+v.natDegree-k)
      (k := u.natDegree+v.natDegree-j) (by omega) (by omega)
    · rw [refl_deg h.hu,refl_deg h.hv]
      omega
    · rw [refl_deg h.hu,refl_deg h.hv]
      omega
    · rw [h.sparse_reversed,e,four,four,refl_deg h.hu,refl_deg h.hv,reflect_add,reflect_add,
        reflect_add,reflect_one,reflect_monomial,revAt_le le_rfl,Nat.sub_self,pow_zero,
        reflect_monomial,reflect_monomial,revAt_le (by omega),revAt_le (by omega)]
      ring

end Packed.Aligned

theorem finite_code {w g : ℕ} {p q : XY} (a : Admissible w g p q)
    (hg : 0 < g) (hg' : g ≤ 11) (hw : w ≤ 7*g+5) (all : Band Packed.Group 43 82) :
    matchRows w g (codes w p q) := by
  obtain ⟨s,r⟩ := reduceRows a hg
  obtain ⟨t,h⟩ := r.fits a hg hg' hw
  obtain ⟨u,v,huv⟩ := h.aligned
  rw [r.as_codes]
  by_cases ht : t < 4
  · exact huv.few h binomials trinomials ht
  · have : t=4 := by have := h.profile.cases; omega
    subst t
    exact huv.large h all

namespace Packed.Rows

def transform (r : Rows) (w : ℕ) (x y : Bool) : Rows :=
  let h := if x then r.rev w else r
  if y then h.swap else h

def front (r : Rows) (w i : ℕ) := if i=0 then r.a else if i=1 then mask w else r.c
def back (r : Rows) (i : ℕ) := if i=0 then r.b else if i=1 then r.m else r.e

@[simp] theorem swap_swap (r : Rows) : r.swap.swap = r := rfl
@[simp] theorem swap_rev (r : Rows) (w : ℕ) : r.swap.rev w = (r.rev w).swap := rfl

theorem common {w g : ℕ} {r s : Rows} (hr : matchRows w g r) (hs : matchRows w g s)
    (hi : (r.rev w).rev w = r) (hi' : (s.rev w).rev w = s) : ∃ x y, r = s.transform w x y := by
  simp only [matchRows, Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hr hs
  have e : r=pattern g ∨ r=(pattern g).swap ∨ r=(pattern g).rev w ∨
      r=((pattern g).rev w).swap := by
    rcases hr.2 with ((e|e)|e)|e
    · exact Or.inl e
    · exact Or.inr (Or.inl (congrArg swap e))
    · right; right; left
      rw [← e,hi]
    · right; right; right
      rw [← e,swap_rev,swap_swap,hi]
  rcases hs.2 with ((h|h)|h)|h <;> rw [← h] at e <;>
    rcases e with e|e|e|e <;>
    (try simp only [swap_rev,swap_swap,hi'] at e) <;>
    first | exact ⟨false,false,e⟩ | exact ⟨false,true,e⟩ |
      exact ⟨true,false,e⟩ | exact ⟨true,true,e⟩
end Packed.Rows

private theorem involutive {w g : ℕ} {p q : XY} (a : Admissible w g p q) :
    ((codes w p q).rev w).rev w = codes w p q := by
  have twice (f : F) (hf : f.natDegree ≤ w-1) :
      flip w (flip w (code f)) = code f := by
    have e := code_reflect (reflect_le hf)
    rw [code_reflect hf,reflect_reflect,Nat.sub_add_cancel a.positive] at e
    exact e.symm
  simp only [codes,Rows.rev,twice _ (rowDegree a.boxA _),twice _ (rowDegree a.boxB _)]

private theorem actual {w : ℕ} {p : XY} (hp : InBox w 3 p) (hb : Binary p) (i j : ℕ) :
    atXY p i j = flag ((code (row w p j)).testBit (8*i) = true) := by
  rw [code_bit',rowCoeff hp]
  rcases hb i j with e|e <;> simp [e,flag]

private theorem rows_read {w g : ℕ} {p q : XY} (a : Admissible w g p q) (hg : 0 < g)
    {i j : ℕ} (hi : i < w) (hj : j < 3) (x y : Bool) :
    let r := (codes w p q).transform w x y
    let m := if x then w-1-i else i
    let n := if y then 2-j else j
    flag ((r.front w j).testBit (8*i) = true) = atXY p m n ∧
    flag ((r.back j).testBit (8*i) = true) = atXY q m n := by
  have f (b : F) (h : b.natDegree ≤ w-1) :
      (flip w (code b)).testBit (8*i) = (code b).testBit (8*(w-1-i)) := by
    have e := code_reflect h
    rw [Nat.sub_add_cancel a.positive] at e
    rw [← e,code_bit',code_bit',coeff_reflect,revAt_le (by omega)]
  have J := rowFull a.boxA a.binaryA (projected a hg).1
  have hh : (mask w).testBit (8*i) = (mask w).testBit (8*(w-1-i)) := by
    simp [mask_bit,hi,show w-1-i < w by omega]
  simp only [actual a.boxA a.binaryA,actual a.boxB a.binaryB]
  interval_cases j <;> cases x <;> cases y <;>
    norm_num [Rows.transform,Rows.front,Rows.back,codes,Rows.rev,Rows.swap,
      f _ (rowDegree a.boxA _), f _ (rowDegree a.boxB _),J,hh]

/-- Congruence under a single pair of simultaneous coordinate reflections.
All masks compared by the classification theorem are zero off this box. -/
def SameClass (w : ℕ) (p q a b : XY) : Prop :=
  ∃ x y : Bool, ∀ i j : ℕ, i < w → j < 3 →
    let m := if x then w-1-i else i
    let n := if y then 2-j else j
    atXY p i j = atXY a m n ∧ atXY q i j = atXY b m n

theorem class_of_match {w g : ℕ} {p q a b : XY}
    (hp : Admissible w g p q) (ha : Admissible w g a b) (hg : 0 < g)
    (hx : matchRows w g (codes w p q)) (hy : matchRows w g (codes w a b)) :
    SameClass w p q a b := by
  obtain ⟨x,y,e⟩ := Rows.common hx hy (involutive hp) (involutive ha)
  refine ⟨x,y,fun i j hi hj => ?_⟩
  have u := rows_read hp hg hi hj false false
  have v := rows_read ha hg hi hj x y
  rw [e] at u
  exact ⟨u.1.symm.trans v.1,u.2.symm.trans v.2⟩

