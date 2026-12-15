import Diffraction.Recovery.ShotRule

/-!
# The exact admissible levels for the three Poisson experiments

Each list records the level and source label. Its sortedness and exact
agreement with all one-site edits are proved from the physical masks.
-/

set_option autoImplicit false
namespace Diffraction.Recovery.Shot
open Enumeration.Manifest Enumeration.Grid Levels
open Diffraction.Continuum.Check (repeaterA repeaterB)

def Physical (d : Mode) (s : Shape) (a b : ℕ) (xs : List Bin) : Prop :=
  ∀ (label : Bool) (r : ℝ),
    (∃ x ∈ Routing.box (dims s),
      power (toggle (sites (pixels s (if label then b else a))) x) d.frequency = r)
    ↔ ∃ v ∈ xs, v.2 = label ∧ (v.1:ℝ) = r

def Represents (xs : List Bin) (label : Bool) (h : Histogram) : Prop :=
  (xs.filter (fun v => v.2 == label)).map Prod.fst = h.map Prod.fst ∧
  ∀ a ∈ h, a.2 ≠ 0

instance (xs : List Bin) (label : Bool) (h : Histogram) :
    Decidable (Represents xs label h) := by unfold Represents; infer_instance

instance (xs : List Bin) : Decidable (Sorted xs) := by unfold Sorted; infer_instance

theorem represents_iff {xs : List Bin} {label : Bool} {h : Histogram} {v : ℕ}
    (he : Represents xs label h) : v ∈ expand h ↔ (v,label) ∈ xs := by
  have e : v ∈ h.map Prod.fst ↔ (v,label) ∈ xs := by
    rw [← he.1,List.mem_map]
    constructor
    · rintro ⟨⟨w,u⟩,hs,rfl⟩
      simp only [List.mem_filter,beq_iff_eq] at hs
      exact hs.2 ▸ hs.1
    intro hv
    exact ⟨(v,label),List.mem_filter.mpr ⟨hv,by simp⟩,rfl⟩
  rw [← e,List.mem_map,mem_expand]
  exact ⟨fun ⟨a,ha,_,h⟩ => ⟨a,ha,h.symm⟩,fun ⟨a,ha,h⟩ => ⟨a,ha,he.2 a ha,h.symm⟩⟩

theorem physical_iff {d : Mode} {s : Shape} {a c : ℕ} {p : Pair}
    {xs : List Bin} {label : Bool} {h : Histogram} (e : Exact d s a p c h)
    (he : Represents xs label h) (r : ℝ) :
    (∃ x ∈ Routing.box (dims s), power (toggle (sites (pixels s a)) x) d.frequency = r)
    ↔ ∃ v ∈ xs, v.2 = label ∧ (v.1:ℝ) = r := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨v,hv,h⟩ := e.contains hx
    exact ⟨(v,label),(represents_iff he).mp hv,rfl,h.symm⟩
  rintro ⟨⟨v,u⟩,hv,rfl,rfl⟩
  exact e.realized ((represents_iff he).mpr hv)

def plane : List Bin :=
  [(36,false),(37,true),(39,true),(43,false),(48,true),(52,true),(57,false),(61,true),(63,true),(64,false)]

theorem plane_sorted : Sorted plane ∧ plane ≠ [] := by decide +kernel

theorem plane_physical : Physical .sixth ⟨6,9,1⟩ pa pb plane := by
  intro label r
  cases label
  · exact physical_iff planeA_exact (by decide +kernel) r
  exact physical_iff planeB_exact (by decide +kernel) r

def forced : List Bin :=
  [(37,false),(41,true),(49,false),(53,false),(61,true),(65,false)]

theorem forced_sorted : Sorted forced ∧ forced ≠ [] := by decide +kernel

theorem forced_physical : Physical .diagonal ⟨7,5,2⟩ fa fb forced := by
  intro label r
  cases label
  · exact physical_iff forcedA_exact (by decide +kernel) r
  exact physical_iff forcedB_exact (by decide +kernel) r

def repeater : List Bin :=
  [(634,false),(648,true),(650,true),(680,false),(692,false),(722,true),(724,true),(738,false)]

theorem repeater_sorted : Sorted repeater ∧ repeater ≠ [] := by decide +kernel

theorem repeater_physical : Physical .quarter ⟨26,9,1⟩ repeaterA repeaterB repeater := by
  intro label r
  cases label
  · exact physical_iff repeaterA_exact (by decide +kernel) r
  exact physical_iff repeaterB_exact (by decide +kernel) r

end Diffraction.Recovery.Shot

