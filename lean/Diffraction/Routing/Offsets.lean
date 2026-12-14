import Diffraction.Routing.Bridge
import Diffraction.Geometry
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Pull a string of k empty fine sites between tile sites back to at most
k/m coarse additions. Each of the two endpoint tiles has at most one
noncentral coordinate. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Routing
open Finset
variable {ι : Type*} {m k : ℕ} {p q u v w : Point ι} {x : ι} {L : Lock ι}

def Near (k : ℕ) (p q : Point ι) : Prop :=
  ∀ i, p i ≤ q i + (k:ℤ) ∧ q i ≤ p i + (k:ℤ)

theorem Near.refl (p : Point ι) : Near 0 p p := fun _ => by omega

theorem Near.next (h : Near k p q) (adj : Corner q u) : Near (k+1) p u := by
  intro i
  have := h i
  have := adj.2 i
  omega

private def flag (m : ℕ) (z : ℤ) : ℤ :=
  if (m:ℤ) ≤ z ∧ z < 2*(m:ℤ) then 0 else 1

private theorem offset_flag {z : ℤ} (hz : 0 ≤ z ∧ z < 3*(m:ℤ)) :
    (flag m z = 0 ∧ (m:ℤ) ≤ z ∧ z < 2*(m:ℤ)) ∨
      (flag m z = 1 ∧ 0 ≤ z ∧ z < 3*(m:ℤ)) := by
  unfold flag
  split <;> omega

variable [DecidableEq ι] [Fintype ι]

private theorem flag_count (hu : u ∈ tile ι m) : (∑ i, flag m (u i)) ≤ 1 := by
  by_cases h : ∀ i, Middle m (u i)
  · have hz (i : ι) : flag m (u i) = 0 := if_pos (h i)
    simp [hz]
  push Not at h
  obtain ⟨i,hi⟩ := h
  rw [sum_eq_single i]
  · unfold flag
    split <;> omega
  · exact fun j _ hj => if_pos (((mem_tile.mp hu).2 j i hj).resolve_right hi)
  · simp

private theorem axis_gap (hm : 0 < m) (hu : u ∈ tile ι m) (hv : v ∈ tile ι m)
    (h : Near (k+1) (place m p u) (place m q v)) (i : ι) :
    3 * ((p i - q i).natAbs:ℤ) ≤ (k/m:ℕ) + 1 + (flag m (u i) + flag m (v i)) := by
  have qr : (k:ℤ) < (m:ℤ)*(((k/m:ℕ):ℤ)+1) := by
    exact_mod_cast Nat.lt_mul_div_succ k hm
  have hu' := offset_flag ((mem_tile.mp hu).1 i)
  have hv' := offset_flag ((mem_tile.mp hv).1 i)
  have hi := h i
  simp only [place,Nat.cast_add,Nat.cast_one] at hi
  by_cases le : p i ≤ q i
  · have os := Geometry.offset hu' hv'
    rw [add_assoc] at os
    apply Geometry.coordinate (u:=u i) (v:=v i) (by omega) qr _ os
    rw [show ((p i-q i).natAbs:ℤ) = q i-p i by omega]
    linarith
  · have os := Geometry.offset hv' hu'
    rw [add_assoc, add_comm (flag m (v i))] at os
    apply Geometry.coordinate (u:=v i) (v:=u i) (by omega) qr _ os
    rw [show ((p i-q i).natAbs:ℤ) = p i-q i by omega]
    linarith

/-- Integral rounding of the summed coordinate inequalities. -/
theorem route_cost (dim : Fintype.card ι ≤ 3) (hm : 0 < m)
    (hu : u ∈ tile ι m) (hv : v ∈ tile ι m)
    (h : Near (k+1) (place m p u) (place m q v)) :
    m * (taxi p q - 1) ≤ k := by
  have bounds := sum_le_sum (s := univ) (fun i _ => axis_gap hm hu hv h i)
  rw [← mul_sum, ← Nat.cast_sum, sum_add_distrib, sum_const,
    card_univ, nsmul_eq_mul, sum_add_distrib] at bounds
  generalize hq : k / m = r at bounds
  have top : (Fintype.card ι:ℤ) * ((r:ℤ)+1) ≤ 3 * ((r:ℤ)+1) :=
    mul_le_mul_of_nonneg_right (by omega) (by omega)
  have := flag_count hu
  have := flag_count hv
  have steps : taxi p q ≤ r + 1 := by
    unfold taxi
    omega
  have endCost := Nat.mul_div_le k m
  rw [hq] at endCost
  exact (Nat.mul_le_mul_left m (show taxi p q - 1 ≤ r by omega)).trans endCost

/-- Project any selected fine slice, including a slice in an outer arm,
onto the corresponding coarse coordinate. -/
def down (m : ℕ) (L : Lock ι) : Lock ι := fun i => (L i).map (· / (3*(m:ℤ)))

omit [DecidableEq ι] [Fintype ι] in
theorem down_valid (hm : 0 < m) (h : Valid x (spread m w) L) : Valid x w (down m L) := by
  have pos : 0 < 3*(m:ℤ) := by omega
  refine ⟨fun i => ?_,by simp [down,h.2.1],?_⟩
  · have hi := h.1 i
    unfold spread at hi
    exact pos_of_mul_pos_right hi pos.le
  · intro i z e
    obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp e
    obtain ⟨lo,hi⟩ := h.2.2 i a ha
    exact ⟨Int.ediv_nonneg lo pos.le,Int.ediv_lt_of_lt_mul pos
      ((show a < 3*(m:ℤ)*w i from hi).trans_eq (mul_comm _ _))⟩

theorem down_scope (hm : 0 < m) (hu : u ∈ tile ι m) (hp : p ∈ box w)
    (h : place m p u ∈ scope (spread m w) L) : p ∈ scope w (down m L) := by
  refine mem_scope.mpr ⟨hp,?_⟩
  intro i z e
  obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp e
  have pos : 0 < 3*(m:ℤ) := by omega
  apply block_coord (v := a % (3*(m:ℤ))) hm ((mem_tile.mp hu).1 i)
    ⟨Int.emod_nonneg _ pos.ne',Int.emod_lt_of_pos _ pos⟩
  rw [Int.mul_ediv_add_emod]
  exact (mem_scope.mp h).2 i _ ha

theorem left_cost (hu : u ∈ tile ι m) (hp : p ∈ box w)
    (h : place m p u x ≤ (k:ℤ)) : m * (p x).toNat ≤ k := by
  have hi := (mem_tile.mp hu).1 x
  have lo := (mem_box.mp hp) x
  unfold place at h
  have nn := mul_nonneg (show 0 ≤ (m:ℤ) by omega) lo.1
  have bound : (m:ℤ) * ((p x).toNat:ℤ) ≤ k := by
    rw [Int.toNat_of_nonneg lo.1]
    linarith
  exact_mod_cast bound

theorem right_cost (hu : u ∈ tile ι m) (hp : p ∈ box w)
    (h : Near k (place m p u) q) (exit : q x + 1 = spread m w x) :
    m * (w x-1-p x).toNat ≤ k := by
  have hi := (mem_tile.mp hu).1 x
  have dx := (h x).2
  have lo := (mem_box.mp hp) x
  have nn := mul_nonneg (show 0 ≤ (m:ℤ) by omega) (show 0 ≤ w x-1-p x by omega)
  unfold place at dx
  unfold spread at exit
  have bound : (m:ℤ) * ((w x-1-p x).toNat:ℤ) ≤ k := by
    rw [Int.toNat_of_nonneg (by omega)]
    linarith
  exact_mod_cast bound

end Diffraction.Routing

