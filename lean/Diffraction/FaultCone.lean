import Diffraction.UniqueFault
import Diffraction.ThinCone

/-! One bounded-angle reading for clean panels and all isolated toggles.
The pair and panel layout are fixed and known. The order of quantifiers
matters: a single detector works simultaneously for every allowed fault.
The theorem gives no lower bound on the separation at that detector. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Twelfth.Copies
open Enumeration.Manifest Enumeration.Grid Recovery Finset AddMonoidAlgebra
open scoped Real

variable {S : Finset Index} {u v : Patch} {w : Site Axis}

def fits (S : Finset Index) (w : Site Axis) :=
  ∀ r ∈ S, ∀ x ∈ Routing.box (dims frame), shift r + x ∈ Routing.box w

theorem confined (hf : fits S w) (b : Bool) (h : allowed S u) :
    (signal S b u).coeff.support ⊆ Routing.box w := by
  have hclean : (pattern S b).coeff.support ⊆ Routing.box w := by
    intro z hz
    obtain ⟨r,hr,x,hx,rfl⟩ := cover_support hz
    exact hf r hr x hx
  rcases u with _|⟨r,x⟩
  · exact hclean
  change r ∈ S ∧ x ∈ Routing.box (dims frame) at h
  intro z hz
  by_cases e : z = shift r + x
  · exact e.symm ▸ hf r h.1 x h.2
  rw [signal,Finsupp.mem_support_iff,toggle_away _ e,← Finsupp.mem_support_iff] at hz
  exact hclean hz

theorem clean_spectrum (S : Finset Index) (b d : Bool) :
    ∀ k, power (pattern S b) k = power (pattern S d) k := by
  intro k
  have c (a : Bool) : power (motif a) k = power (motif false) k := by
    cases a
    · rfl
    exact (sites_power_iff.mpr Atlas.area54.1.same k).symm
  have h (a : Bool) : power (pattern S a) k =
      ‖∑ r ∈ S, phasor k (shift r)‖^2 * power (motif a) k := by
    simp only [power,pattern,map_sum,map_mul,evaluate_single,Complex.ofReal_one,one_mul,
      ← sum_mul,norm_mul,mul_pow]
  rw [h b,h d,c b,c d]

theorem lag_bound (S : Finset Index) (b : Bool) (u : Patch) (x : Site Axis) :
    ∃ n : ℤ, (correlation (signal S b u)).coeff x =
      (correlation (pattern S b)).coeff x + n ∧ |n| ≤ 2 := by
  rcases u with _|⟨r,z⟩
  · exact ⟨0,by simp [signal]⟩
  exact (binary S b).toggle_change _ _

theorem bounded (S : Finset Index) (b d : Bool) (u v : Patch) :
    Cone.bounded (signal S b u) (signal S d v) := by
  intro x
  obtain ⟨n,hn,p⟩ := lag_bound S b u x
  obtain ⟨m,hm,q⟩ := lag_bound S d v x
  rw [abs_le] at p q
  refine ⟨n-m,?_,abs_le.mpr (by omega)⟩
  rw [coeff_sub,Finsupp.sub_apply,hn,hm,power_eq_iff.mp (clean_spectrum S b d),Int.cast_sub]
  ring

def resolves (S : Finset Index) (k : Frequency Axis) :=
  ∀ (b d : Bool) (u v : Patch), allowed S u → allowed S v →
    power (signal S b u) k = power (signal S d v) k → result b u = result d v

theorem solves (hs : S.Nonempty) (hw : ∀ i, 0 < w i) (hd : w 2 = 1) (hf : fits S w)
    {m : ℤ} (hm : 0 < m) (j : ℤ) : resolves S (Cone.point w m j) := by
  intro b d u v hu hv e
  apply unique_full hs hu hv
  exact (Cone.complete hw hd hm j (confined hf b hu) (confined hf d hv)
    (bounded S b d u v)).mp e

theorem near_axis (hs : S.Nonempty) (hw : ∀ i, 0 < w i) (hd : w 2 = 1) (hf : fits S w)
    {ε : ℝ} (he : 0 < ε) :
    ∃ k : Frequency Axis, |k 0| + |k 1| < ε ∧ k 2 = 0 ∧ resolves S k := by
  obtain ⟨m,j,hm,h,hz⟩ := Cone.tilt hw he
  exact ⟨_,h,hz,solves hs hw hd hf hm j⟩

theorem off_order (h : 1 < #S) {k : Frequency Axis} (hk : resolves S k) :
    ∀ c, k ≠ frequency c := by
  intro c e
  subst k
  obtain ⟨r,hr,s,hs,ne⟩ := one_lt_card.mp h
  have hx : xyz 0 0 0 ∈ Routing.box (dims frame) := by rw [coords];decide
  have same := (cannot_locate false hr hs ne hx).2 c
  have bad := hk false false (some (r,xyz 0 0 0)) (some (s,xyz 0 0 0))
    (show r ∈ S ∧ _ from ⟨hr,hx⟩) (show s ∈ S ∧ _ from ⟨hs,hx⟩)
    (congrArg (fun a : ℂ => ‖a‖^2) same)
  simp [result,ne] at bad

def panel (a b : ℕ) : Finset Index :=
  ((range a).image (fun i : ℕ => (i:ℤ))) ×ˢ ((range b).image (fun i : ℕ => (i:ℤ)))

def panelBox (a b : ℕ) : Site Axis := xyz (12*a) (12*b) 1

theorem panel_fits (a b : ℕ) : fits (panel a b) (panelBox a b) := by
  intro r hr x hx
  obtain ⟨u,v⟩ := mem_product.mp hr
  obtain ⟨i,hi,ei⟩ := mem_image.mp u
  obtain ⟨j,hj,ej⟩ := mem_image.mp v
  rw [mem_range] at hi hj
  rw [coords] at hx
  simp only [frame,Nat.cast_ofNat] at hx
  rw [Routing.mem_box]
  intro k
  rcases Enumeration.Grid.axes k with rfl|rfl|rfl <;>
    simp only [Pi.add_apply,shift,panelBox,xyz_x,xyz_y,xyz_z] <;> omega

theorem rectangular {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {ε : ℝ} (he : 0 < ε) :
    ∃ k : Frequency Axis, |k 0| + |k 1| < ε ∧ k 2 = 0 ∧ resolves (panel a b) k := by
  have hs : (panel a b).Nonempty :=
    ⟨(0,0),mem_product.mpr ⟨mem_image.mpr ⟨0,mem_range.mpr ha,by simp⟩,
      mem_image.mpr ⟨0,mem_range.mpr hb,by simp⟩⟩⟩
  have hw : ∀ i, 0 < panelBox a b i := by
    intro k
    rcases Enumeration.Grid.axes k with rfl|rfl|rfl <;> simp [panelBox,ha,hb]
  exact near_axis hs hw rfl (panel_fits a b) he

end Diffraction.Twelfth.Copies
