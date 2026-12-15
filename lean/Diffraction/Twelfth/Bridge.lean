import Diffraction.Twelfth.Decision
import Diffraction.Atlas.Examples

set_option autoImplicit false
namespace Diffraction.Twelfth
open Enumeration.Manifest Enumeration.Grid Recovery Finset
open scoped Real

/-! Both physical clean masks and every one-site toggle in the box.
The output records the side (false for A, true for B) and the point. -/

def side (b : Bool) := if b then pb else pa

def ticket (b : Bool) (x : Routing.Point Axis) : ℕ :=
  (if b then 55 else 1) + pos frame x

def unpack (t : ℕ) : Option (Bool × Routing.Point Axis) :=
  if t = 0 then none else if t ≤ 54 then some (false,voxel frame (t-1))
  else some (true,voxel frame (t-55))

theorem ticket_spec (b : Bool) {x : Routing.Point Axis}
    (hx : x ∈ Routing.box (dims frame)) :
    ticket b x < 109 ∧ unpack (ticket b x) = some (b,x) ∧
    label (ticket b x) = toggle (sites (pixels frame (side b))) x := by
  have h : pos frame x < 54 := pos_lt hx
  cases b
  · have lo : 1 + pos frame x ≠ 0 := by omega
    have hi : 1 + pos frame x ≤ 54 := by omega
    simp only [ticket,side,Bool.false_eq_true,↓reduceIte,unpack,label,if_neg lo,if_pos hi,
      show 1 + pos frame x - 1 = pos frame x by omega,voxel_pos hx]
    simp
    omega
  have lo : 55 + pos frame x ≠ 0 := by omega
  have hi : ¬55 + pos frame x ≤ 54 := by omega
  simp only [ticket,side,↓reduceIte,unpack,label,if_neg lo,if_neg hi,
    show 55 + pos frame x - 55 = pos frame x by omega,voxel_pos hx]
  simp
  omega

noncomputable def observe (m : Recovery.Mask Axis) : Report :=
  (power m (frequency 1),power m (frequency 12))

noncomputable def identify (z : Report) := unpack (decode z)

theorem identify_toggle (b : Bool) {x : Routing.Point Axis}
    (hx : x ∈ Routing.box (dims frame)) {z : Report}
    (h : error (observe (toggle (sites (pixels frame (side b))) x)) z < gap / 2) :
    identify z = some (b,x) := by
  obtain ⟨ht,hu,he⟩ := ticket_spec b hx
  rw [← he] at h
  rw [identify,exact_recovery ht h,hu]

theorem clean (b : Bool) :
    observe (sites (pixels frame (side b))) = report 1 12 0 := by
  have e : ∀ k, power (sites (pixels frame pa)) k = power (sites (pixels frame pb)) k :=
    sites_power_iff.mpr Atlas.area54.1.same
  cases b
  · rfl
  change (power (sites (pixels frame pb)) (frequency 1),
    power (sites (pixels frame pb)) (frequency 12)) = _
  rw [← e,← e]
  rfl

theorem identify_clean (b : Bool) {z : Report}
    (h : error (observe (sites (pixels frame (side b)))) z < gap / 2) :
    identify z = none := by
  rw [clean] at h
  rw [identify,exact_recovery (by decide : 0 < 109) h]
  rfl

/-- One detector on this grid sees just the residue and the toggle sign
on a fixed side. There are fewer such combinations than sites. -/
theorem single_insufficient (c : ℕ) :
    ∃ i < 54, ∃ j < 54, i ≠ j ∧ reading c (i+1) = reading c (j+1) := by
  let f := fun i => (phaseIndex c i % 12,pa.testBit i)
  have hc : #((range 12) ×ˢ (univ : Finset Bool)) < #(range 54) := by decide
  have hf : Set.MapsTo f ↑(range 54) ↑((range 12) ×ˢ (univ : Finset Bool)) :=
    fun i _ => mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)), mem_univ _⟩
  obtain ⟨i,hi,j,hj,ne,h⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc hf
  rw [mem_range] at hi hj
  refine ⟨i,hi,j,hj,ne,?_⟩
  have he : phaseIndex c i % 12 = phaseIndex c j % 12 ∧ pa.testBit i = pa.testBit j :=
    Prod.mk.inj h
  rw [reading_eq (show i+1 < 109 by omega), reading_eq (show j+1 < 109 by omega)]
  simp [code,show i+1 ≤ 54 by omega,show j+1 ≤ 54 by omega,flip,unit,he.1,he.2]

end Diffraction.Twelfth
