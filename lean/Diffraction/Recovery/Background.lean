import Diffraction.Recovery.Crossing

/-!
# Common cell factors and backgrounds in the scalar optical model

An incoherent offset cancels at each frequency. A coherent real pedestal
on the full box instead distinguishes homometric pairs with opposite
crossing states. An external point has an even stronger conclusion.
-/

set_option autoImplicit false
noncomputable section
namespace Diffraction.Recovery
open AddMonoidAlgebra Finset
open Diffraction.Routing (Face Cross box mem_box)

variable {D : Type*} [Fintype D] {a b : Mask D} {A B : Routing.Mask D}

theorem cell_factor (k : Frequency D) (z : ℂ) (a : Mask D) :
    ‖z * evaluate k a‖^2 = ‖z‖^2 * power a k := by
  rw [norm_mul,mul_pow,power]

theorem comparison (k : Frequency D) (z : ℂ) (hz : z ≠ 0) (offset : ℝ) :
    ‖z * evaluate k a‖^2 + offset = ‖z * evaluate k b‖^2 + offset ↔
      power a k = power b k := by
  rw [cell_factor,cell_factor,add_right_cancel_iff,mul_right_inj' (pow_ne_zero 2
    (norm_ne_zero_iff.mpr hz))]

theorem common_background (h : Routing.Homometric A B) (k : Frequency D)
    (z : ℂ) (offset : ℝ) :
    ‖z * evaluate k (sites A)‖^2 + offset = ‖z * evaluate k (sites B)‖^2 + offset := by
  rw [cell_factor,cell_factor,sites_power_iff.mpr h k]

variable [DecidableEq D] {w o : Site D} {i : D} {r : ℝ}

def pedestal (w : Site D) (r : ℝ) : Mask D := ∑ z ∈ box w, single z r

theorem pedestal_coeff (w : Site D) (r : ℝ) (x : Site D) :
    (pedestal w r).coeff x = if x ∈ box w then r else 0 := by
  simp only [pedestal,coeff_sum,Finsupp.finsetSum_apply,coeff_single,
    Finsupp.single_apply,sum_ite_eq']

theorem pedestal_separates (hr : r ≠ 0) (h : Routing.Homometric A B)
    (hA : Cross i Face w A) (hB : ¬ Cross i Face w B) (ha : A ⊆ box w) (hb : B ⊆ box w) :
    ∃ k, power (sites A + pedestal w r) k ≠ power (sites B + pedestal w r) k := by
  apply reference_separates (c := w-1) _ _ h hA hB hb
  · obtain ⟨x,hx,_⟩ := hA
    intro he
    have hn := pedestal_coeff w r x
    rw [he,if_pos (ha hx.mem)] at hn
    exact hr hn.symm
  · intro x
    have hm : x ∈ box w ↔ w-1-x ∈ box w := by
      simp only [mem_box,Pi.sub_apply,Pi.one_apply]
      apply forall_congr'
      intro j
      omega
    simp only [pedestal_coeff,hm]

/-- Every point outside the known finite box resolves the residual
inversion. The argument treats either side of every coordinate face. -/
theorem external_point_box (hr : r ≠ 0) (ho : o ∉ box w) (ha : A ⊆ box w) (hb : B ⊆ box w)
    (h : Routing.Homometric A B)
    (h' : ∀ k, power (sites A + single o r) k = power (sites B + single o r) k) : A = B := by
  rcases point_reference hr (sites_power_iff.mpr h) h' with e|e
  · simpa only [sites_support] using congrArg (fun a : Mask D => a.coeff.support) e
  have hmid (x : Site D) (hx : x ∈ A) (hy : o+o-x ∈ B) : False := by
    apply ho
    rw [mem_box]
    intro j
    have h₁ := mem_box.mp (ha hx) j
    have h₂ := mem_box.mp (hb hy) j
    simp only [Pi.sub_apply,Pi.add_apply] at h₂
    omega
  have hs (x : Site D) : x ∈ A ↔ o+o-x ∈ B := by
    rw [← sites_support A,← sites_support B,Finsupp.mem_support_iff,Finsupp.mem_support_iff,e]
  ext x
  constructor
  · intro hx
    exact (hmid x hx ((hs x).mp hx)).elim
  · intro hx
    have he := hs (o+o-x)
    rw [sub_sub_cancel] at he
    exact (hmid _ (he.mpr hx) (by rwa [sub_sub_cancel])).elim

end Diffraction.Recovery

