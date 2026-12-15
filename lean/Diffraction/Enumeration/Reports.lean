import Diffraction.Enumeration.Recorded
import Diffraction.Enumeration.Records.Data

/-! Reported results of the independent programs.

Every key is compared to the mathematical manifest and every hit is
checked using its actual masks. Job agreement concerns symmetry classes,
so repeated hits or different orientations do not change the result.

The counters below are sums from the supplied run logs. Their interpretation
as work done during particular executions is an empirical statement.
The mathematical census and sharp minima do not import this module. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 65536
noncomputable section
namespace Diffraction.Enumeration.Records
open Manifest (Shape boxes)
open Atlas (Entry)

theorem planar_manifest : planar.map (fun t => t.main.key) =
    (boxes false 1 55).flatMap jobs := by decide +kernel

theorem spatial_manifest : spatial.map (fun t => t.main.key) =
    (boxes true 1 72).flatMap jobs := by decide +kernel

theorem job_counts : planar.length = 712 ∧ spatial.length = 1158 := by decide +kernel

theorem planar_agreement (t : Row) (h : t ∈ planar) : Agrees t :=
  Row.agrees (List.all_eq_true.mp planar_check _ h)

theorem spatial_agreement (t : Row) (h : t ∈ spatial) : Agrees t :=
  Row.agrees (List.all_eq_true.mp spatial_check _ h)

theorem planar_jobs {s : Shape} (hs : s ∈ boxes false 1 55) {k : Key} (hk : k ∈ jobs s) :
    ∃! t, t ∈ planar ∧ t.main.key = k ∧ Agrees t :=
  matched planar_agreement planar_manifest hs hk

theorem spatial_jobs {s : Shape} (hs : s ∈ boxes true 1 72) {k : Key} (hk : k ∈ jobs s) :
    ∃! t, t ∈ spatial ∧ t.main.key = k ∧ Agrees t :=
  matched spatial_agreement spatial_manifest hs hk

private theorem all_ids :
    let planes := pool planar
    let spaces := pool spatial
    Atlas.entries.all (fun x =>
      (planes.testBit x.id == decide (x.s.depth = 1)) &&
      (spaces.testBit x.id == decide (2 ≤ x.s.depth))) = true := by decide +kernel

/-- Both planar programs report precisely the planar entries in the atlas,
and the spatial programs precisely its spatial entries. -/
theorem classes (x : Entry) (hx : x ∈ Atlas.entries) :
    ((∃ t ∈ planar, t.main.reports x) ↔ x.s.depth = 1) ∧
    ((∃ t ∈ planar, t.independent.reports x) ↔ x.s.depth = 1) ∧
    ((∃ t ∈ spatial, t.main.reports x) ↔ 2 ≤ x.s.depth) ∧
    ((∃ t ∈ spatial, t.independent.reports x) ↔ 2 ≤ x.s.depth) := by
  have h := List.all_eq_true.mp all_ids x hx
  rw [Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at h
  have p := (pool_iff planar planar_agreement x hx).symm
  have s := (pool_iff spatial spatial_agreement x hx).symm
  rw [h.1,decide_eq_true_eq] at p
  rw [h.2,decide_eq_true_eq] at s
  have eq (l : List Row) (ok : ∀ t ∈ l, Agrees t) :
      (∃ t ∈ l, t.independent.reports x) ↔ ∃ t ∈ l, t.main.reports x :=
    exists_congr fun t => and_congr_right fun ht => ((ok t ht).independent.classes x).symm
  exact ⟨p,(eq _ planar_agreement).trans p,s,(eq _ spatial_agreement).trans s⟩

def controls := spatial.filterMap Row.control

theorem control_cases : controls.map Run.key =
    [⟨⟨5,7,2⟩,3,⟨4,6,2⟩⟩,⟨⟨6,5,2⟩,3,⟨3,2,1⟩⟩,⟨⟨6,6,2⟩,3,⟨3,4,1⟩⟩,
     ⟨⟨6,6,2⟩,3,⟨4,5,2⟩⟩,⟨⟨7,5,2⟩,3,⟨4,2,1⟩⟩] := by decide +kernel

theorem control_agreement (q : Run) (hq : q ∈ controls) :
    ∃ t ∈ spatial, t.control = some q ∧ Match t.main q := by
  obtain ⟨t,ht,eq⟩ := List.mem_filterMap.mp hq
  exact ⟨t,ht,eq,(spatial_agreement t ht).control q eq⟩

def solved := controls.filter (fun q => !q.hits.isEmpty)

theorem solved_cases : solved.map Run.key =
    [⟨⟨6,6,2⟩,3,⟨3,4,1⟩⟩,⟨⟨6,6,2⟩,3,⟨4,5,2⟩⟩] := by decide +kernel

theorem solved_iff (q : Run) :
    q ∈ solved ↔ q ∈ controls ∧ ∃ x, q.reports x := by
  rw [solved,List.mem_filter]
  refine and_congr_right fun hq => ?_
  obtain ⟨_,_,_,e⟩ := control_agreement q hq
  rcases h : q.hits with _|⟨z,l⟩
  · simp [Run.reports,h]
  have hz : z ∈ q.hits := by simp [h]
  exact iff_of_true rfl ⟨_,z,hz,(e.sound z hz).correct⟩

def bands := planar.filter (fun t => t.main.key.axis == 3)
def lines := planar.filter (fun t => t.main.key.axis != 3)

theorem recorded_counts :
    bands.length = 619 ∧ lines.length = 93 ∧
    (bands.map (fun t => t.main.generated)).sum = 323660392 ∧
    (bands.map (fun t => t.main.examined)).sum = 49856283444 ∧
    (lines.map (fun t => t.main.generated)).sum = 506772884 := by decide +kernel

theorem recorded_hits :
    (planar.map (fun t => t.main.hits.length)).sum = 14 ∧
    (planar.map (fun t => t.independent.hits.length)).sum = 14 ∧
    (spatial.map (fun t => t.main.hits.length)).sum = 2153 ∧
    (spatial.map (fun t => t.independent.hits.length)).sum = 1342 ∧
    (controls.map (fun q => q.hits.length)).sum = 36 := by decide +kernel

end Diffraction.Enumeration.Records
