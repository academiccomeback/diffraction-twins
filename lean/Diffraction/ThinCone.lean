import Diffraction.Recovery.Angle
import Diffraction.Recovery.Periodic
import Diffraction.Enumeration.Grid
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-! Put a detector arbitrarily close to the optical axis. Multiplying
the integer lag index by a positive integer preserves its injectivity.
An integer frequency shift then folds this detector into a prescribed
small neighbourhood of the origin. All comparisons use exact powers. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Recovery.Cone
open Enumeration.Manifest Enumeration.Grid Finset
open scoped Real

variable {w : Site Axis} {m : ℤ}

def slope (w : Site Axis) := 2 * w 0 - 1

def step (m j : ℤ) : ℝ := (m:ℝ) * (angle / (2*π)) - j

def point (w : Site Axis) (m j : ℤ) : Frequency Axis :=
  ![step m j,(slope w:ℝ) * step m j,0]

def index (w : Site Axis) (m : ℤ) := xyz m (slope w * m) 0

def bounded (a b : Mask Axis) :=
  ∀ u, ∃ n : ℤ, (correlation a - correlation b).coeff u = n ∧ |n| ≤ 4

theorem signed_index (hw : ∀ i, 0 < w i) (hd : w 2 = 1) (hm : 0 < m) :
    Set.InjOn (lagNumber (index w m)) {u | SignedRange w u} := by
  have eq (x : Site Axis) (hx : SignedRange w x) :
      lagNumber (index w m) x = m * lagNumber (stride3 w) x := by
    have z : x 2 = 0 := by have := hx 2;omega
    simp [lagNumber,Fin.sum_univ_three,index,slope,stride3,z]
    ring
  intro x hx y hy e
  rw [eq _ hx,eq _ hy] at e
  exact stride3_inj hw hx hy (mul_left_cancel₀ hm.ne' e)

theorem fold (w : Site Axis) (m j : ℤ) (a : Mask Axis) :
    power a (point w m j) = power a (detectorFrequency (index w m) angle) := by
  let shift := xyz (-j) (-(slope w*j)) 0
  have h : point w m j =
      fun i => detectorFrequency (index w m) angle i + (shift i:ℝ) := by
    funext i
    fin_cases i <;> simp [point,step,detectorFrequency,index,shift] <;> ring
  rw [h,power_periodic]

theorem complete (hw : ∀ i, 0 < w i) (hd : w 2 = 1) (hm : 0 < m) (j : ℤ)
    {a b : Mask Axis} (ha : a.coeff.support ⊆ Routing.box w)
    (hb : b.coeff.support ⊆ Routing.box w) (hs : bounded a b) :
    power a (point w m j) = power b (point w m j) ↔ ∀ q, power a q = power b q := by
  refine ⟨?_,fun h => h _⟩
  intro h
  rw [fold,fold] at h
  apply power_eq_iff.mpr
  apply sub_eq_zero.mp
  apply detector_zero _ hs (lagNumber (index w m)) _ angle_cos
    (fun u => frequency_phase _ u _)
  · rw [map_sub,evaluate_correlation,evaluate_correlation,h,sub_self]
  · simp only [map_sub,invert_correlation]
  apply (signed_index hw hd hm).mono
  intro z hz
  rcases mem_insert.mp hz with e|e
  · subst z
    exact fun a => ⟨neg_lt_zero.mpr (hw a),hw a⟩
  exact difference_inside ha hb e

theorem tilt (hw : ∀ i, 0 < w i) {ε : ℝ} (he : 0 < ε) :
    ∃ m j : ℤ, 0 < m ∧ |point w m j 0| + |point w m j 1| < ε ∧ point w m j 2 = 0 := by
  let p : ℝ := slope w
  have hp : 0 < p := by
    have h : 0 < slope w := by have := hw 0;unfold slope;omega
    unfold p
    exact_mod_cast h
  obtain ⟨n,hn⟩ := exists_nat_gt ((p+1)/ε)
  have hnR : (0:ℝ) < (n:ℝ) := lt_trans (by positivity) hn
  have hn₀ : 0 < n := by exact_mod_cast hnR
  obtain ⟨j,m,hm,_,hs⟩ := Real.exists_int_int_abs_mul_sub_le (angle / (2*π)) hn₀
  refine ⟨m,j,hm,?_,rfl⟩
  change |step m j| + |p * step m j| < ε
  rw [abs_mul,abs_of_pos hp,← one_add_mul]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 1+p)) ?_
  rw [← mul_div_assoc,mul_one,div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ he] at hn
  nlinarith

theorem universal (hw : ∀ i, 0 < w i) (hd : w 2 = 1) {ε : ℝ} (he : 0 < ε) :
    ∃ k : Frequency Axis, |k 0| + |k 1| < ε ∧ k 2 = 0 ∧
      ∀ a b : Mask Axis, a.coeff.support ⊆ Routing.box w →
        b.coeff.support ⊆ Routing.box w → bounded a b →
        (power a k = power b k ↔ ∀ q, power a q = power b q) := by
  obtain ⟨m,j,hm,hk,hz⟩ := tilt hw he
  exact ⟨_,hk,hz,fun _ _ ha hb hs => complete hw hd hm j ha hb hs⟩

end Diffraction.Recovery.Cone
