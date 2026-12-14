import Diffraction.Recovery.Toggle
import Diffraction.Routing.Optics

/-!
# A single edit separates opposite crossing states

This file also identifies the finite-set displacement histogram from
the routing model with the full physical intensity in any dimension.
-/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Recovery
open AddMonoidAlgebra Finset
open Diffraction.Routing (Face Reach Cross box mem_box)

variable {D : Type*} {A B : Routing.Mask D} {a b : Mask D} {w : Site D} {i : D}

/-- Set a real coefficient of one at each occupied site. -/
def sites (A : Routing.Mask D) : Mask D := ∑ x ∈ A, single x 1

section Histogram

variable [Fintype D]

theorem sites_coeff (A : Routing.Mask D) (x : Site D) :
    (sites A).coeff x = if x ∈ A then 1 else 0 := by
  simp only [sites, coeff_sum, Finsupp.finsetSum_apply, coeff_single,
    Finsupp.single_apply, sum_ite_eq']

theorem sites_binary (A : Routing.Mask D) : Binary (sites A) := by
  intro x
  rw [sites_coeff]
  split <;> simp

@[simp] theorem sites_support (A : Routing.Mask D) : (sites A).coeff.support = A := by
  ext x
  simp [Finsupp.mem_support_iff, sites_coeff]

theorem evaluate_sites (A : Routing.Mask D) (k : Frequency D) :
    evaluate k (sites A) = ∑ x ∈ A, phasor k x := by
  simp only [sites, map_sum, evaluate_single, Complex.ofReal_one, one_mul]

theorem sites_correlation (A : Routing.Mask D) (d : Site D) :
    (correlation (sites A)).coeff d = (Routing.correlation A d : ℝ) := by
  simp only [correlation, sites, map_sum, invert_single, mul_sum, sum_mul,
    single_mul_single, one_mul, coeff_sum, Finsupp.finsetSum_apply, coeff_single,
    Finsupp.single_apply, Routing.correlation, card_filter, sum_product, Nat.cast_sum,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero, sub_eq_add_neg]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
    split_ifs <;> first | rfl | solve_by_elim [Eq.symm]

theorem sites_power_iff :
    (∀ k, power (sites A) k = power (sites B) k) ↔ Routing.Homometric A B := by
  rw [power_eq_iff]
  constructor
  · intro he d
    have hd := congrArg (fun p : Mask D => p.coeff d) he
    rw [sites_correlation, sites_correlation] at hd
    exact_mod_cast hd
  · intro h
    apply AddMonoidAlgebra.ext
    ext d
    rw [sites_correlation, sites_correlation, h d]

end Histogram

private theorem start_site {u : Site D} (hr : Reach i Face A u) :
    ∃ z ∈ A, z i = 0 := by
  induction hr with
  | @start p hp he => exact ⟨p,hp,he⟩
  | next _ _ _ ih => exact ih

private theorem translate_reach {u : Site D} (hr : Reach i Face A u) (d : Site D)
    (hm : ∀ z ∈ A, z+d ∈ B) (hd : d i = 0) :
    Reach i Face B (u+d) := by
  induction hr with
  | @start p hp he => exact .start (hm p hp) (by simp [he,hd])
  | @next p q _ hq hadj ih =>
    refine .next ih (hm q hq) ?_
    obtain ⟨j,hj,hr⟩ := hadj
    refine ⟨j,?_,fun k hk => by simp only [Pi.add_apply, hr k hk]⟩
    simp only [Pi.add_apply]
    omega

private theorem invert_reach {u : Site D} (hr : Reach i Face A u) (c : Site D)
    (hm : ∀ z ∈ A, c-z ∈ B) (ht : Reach i Face B (c-u)) :
    ∃ z, z i = 0 ∧ Reach i Face B (c-z) := by
  induction hr with
  | @start p _ he => exact ⟨p,he,ht⟩
  | @next p q hp _ hadj ih =>
    apply ih
    refine .next ht (hm p hp.mem) ?_
    obtain ⟨j,hj,hr⟩ := hadj
    refine ⟨j,?_,fun k hk => by simp only [Pi.sub_apply, hr k hk]⟩
    simp only [Pi.sub_apply]
    omega

/-- If a full-width path maps into a mask confined to the same electrode
slab, a translation or central inversion still gives a full-width path. -/
theorem cross_transport (hA : Cross i Face w A)
    (hB : ∀ z ∈ B, 0 ≤ z i ∧ z i < w i)
    (he : (∃ d : Site D, ∀ z ∈ A, z+d ∈ B) ∨ (∃ c : Site D, ∀ z ∈ A, c-z ∈ B)) :
    Cross i Face w B := by
  obtain ⟨u,hu,hr⟩ := hA
  obtain ⟨v,hv,hl⟩ := start_site hu
  rcases he with ⟨d,hd⟩ | ⟨c,hc⟩
  · have h₁ := hB _ (hd v hv)
    have h₂ := hB _ (hd u hu.mem)
    simp only [Pi.add_apply] at h₁ h₂
    have hzero : d i = 0 := by omega
    exact ⟨u+d,translate_reach hu d hd hzero,by simp [hzero,hr]⟩
  · have h₁ := hB _ (hc v hv)
    have h₂ := hB _ (hc u hu.mem)
    simp only [Pi.sub_apply] at h₁ h₂
    have hzero : (c-u) i = 0 := by simp only [Pi.sub_apply]; omega
    obtain ⟨z,hz,hreach⟩ := invert_reach hu c hc (.start (hc u hu.mem) hzero)
    exact ⟨c-z,hreach,by simp only [Pi.sub_apply]; omega⟩

variable [Fintype D] [DecidableEq D]

/-- For any two sites, at least one frequency distinguishes their toggles
in a homometric pair of opposite face-crossing states. Equal contacts
are unnecessary once the common slab is known. -/
theorem single_edit_separates (x y : Site D) (h : Routing.Homometric A B)
    (hA : Cross i Face w A) (hB : ¬ Cross i Face w B) (hb : B ⊆ box w) :
    ∃ k, power (toggle (sites A) x) k ≠ power (toggle (sites B) y) k := by
  by_contra! he
  apply hB
  apply cross_transport hA (fun z hz => mem_box.mp (hb hz) i)
  rcases theorem2 (sites_binary A) (sites_binary B) x y (sites_power_iff.mpr h) he with ht | hr
  · left
    refine ⟨y-x, fun z hz => ?_⟩
    have hn : (sites A).coeff z ≠ 0 := Finsupp.mem_support_iff.mp (by simpa using hz)
    rw [ht, ← Finsupp.mem_support_iff, sites_support] at hn
    exact hn
  · right
    refine ⟨x+y, fun z hz => ?_⟩
    have hn : (sites A).coeff z ≠ 0 := Finsupp.mem_support_iff.mp (by simpa using hz)
    rw [hr, ← Finsupp.mem_support_iff, sites_support] at hn
    exact hn

private theorem opposite_distinct (hA : Cross i Face w A) (hB : ¬ Cross i Face w B)
    (hb : B ⊆ box w) (c : Site D)
    (h : sites A = sites B ∨ ∀ z, (sites A).coeff z = (sites B).coeff (c-z)) : False := by
  apply hB
  apply cross_transport hA (fun z hz => mem_box.mp (hb hz) i)
  rcases h with he | he
  · left
    refine ⟨0, fun z hz => ?_⟩
    rw [add_zero]
    have he' := congrArg (fun p : Mask D => p.coeff.support) he
    rw [sites_support,sites_support] at he'
    exact he' ▸ hz
  · right
    refine ⟨c, fun z hz => ?_⟩
    have hn : (sites A).coeff z ≠ 0 := Finsupp.mem_support_iff.mp (by simpa using hz)
    rw [he, ← Finsupp.mem_support_iff, sites_support] at hn
    exact hn

theorem reference_separates {t : Mask D} {c : Site D} (ht : t ≠ 0)
    (hc : ∀ x, t.coeff x = t.coeff (c-x))
    (h : Routing.Homometric A B)
    (hA : Cross i Face w A) (hB : ¬ Cross i Face w B) (hb : B ⊆ box w) :
    ∃ k, power (sites A+t) k ≠ power (sites B+t) k := by
  by_contra! he
  exact opposite_distinct hA hB hb c (theorem8 ht hc (sites_power_iff.mpr h) he)

theorem sites_box_symmetric (w z : Site D) :
    (sites (box w)).coeff z = (sites (box w)).coeff (w-1-z) := by
  rw [sites_coeff,sites_coeff]
  have h : z ∈ box w ↔ w-1-z ∈ box w := by
    simp only [mem_box, Pi.sub_apply, Pi.one_apply]
    apply forall_congr'
    intro j
    omega
  simp only [h]

omit [DecidableEq D] in
theorem sites_sdiff (h : A ⊆ B) : sites (B \ A) = sites B - sites A := by
  rw [eq_sub_iff_add_eq]
  exact sum_sdiff h

/-- Taking complements in the same rectangular box always separates
opposite crossing states with equal clean intensities. -/
theorem complements_separate (h : Routing.Homometric A B)
    (hA : Cross i Face w A) (hB : ¬ Cross i Face w B) (ha : A ⊆ box w) (hb : B ⊆ box w) :
    ∃ k, power (sites (box w \ A)) k ≠ power (sites (box w \ B)) k := by
  by_contra! he
  have ht : sites (box w) ≠ 0 := by
    obtain ⟨u,hu,_⟩ := hA
    have hu' : u ∈ (sites (box w)).coeff.support := by rw [sites_support]; exact ha hu.mem
    intro hz
    simp [hz] at hu'
  rw [sites_sdiff ha, sites_sdiff hb] at he
  exact opposite_distinct hA hB hb (w-1)
    (complement ht (sites_box_symmetric w) (sites_power_iff.mpr h) he)

end Diffraction.Recovery
