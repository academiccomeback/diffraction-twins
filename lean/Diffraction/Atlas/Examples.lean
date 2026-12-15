import Diffraction.Atlas.Bounds
import Diffraction.Concrete

set_option autoImplicit false
noncomputable section
namespace Diffraction.Atlas
open Finset Routing

open Enumeration Enumeration.Manifest Enumeration.Grid


/-! Link the public row integers to the same graph, lag and coordinate
tests as the full atlas. IDs are one-based, as in the paper. -/

def get (j : ℕ) := entries[j-1]?.getD
  ⟨0,⟨0,0,0⟩,0,0,0,0,0,0,0,0,0,0,false,false,0⟩

theorem get_mem (j : ℕ) (h : j ≤ 262) : get j ∈ entries := by
  have lo : j-1 < entries.length := by rw [class_count];omega
  rw [get,List.getElem?_eq_getElem lo]
  exact List.getElem_mem _

theorem id_at (j : ℕ) (lo : 1 ≤ j) (hi : j ≤ 262) : (get j).id = j := by
  have length : j-1 < entries.length := by rw [class_count];omega
  have t := congrArg (fun l : List ℕ => l[j-1]?) sequential
  simp only [List.getElem?_map,List.getElem?_eq_getElem length,Option.map_some,
    List.getElem?_range, show j-1 < 262 by omega] at t
  rw [get,List.getElem?_eq_getElem length]
  simpa [Nat.sub_add_cancel lo] using t

theorem distinct_entries : (entries.map Entry.id).Nodup := by
  rw [sequential]
  exact List.nodup_range.map (fun a b e => Nat.succ.inj e)

theorem of_id {x : Entry} (h : x ∈ entries) {j : ℕ} (i : x.id = j)
    (lo : 1 ≤ j) (hi : j ≤ 262) : x = get j := by
  have t := List.inj_on_of_nodup_map distinct_entries
  exact t h (get_mem _ hi) (i.trans (id_at _ lo hi).symm)

def Achieves (s : Shape) (a b xy xz : ℕ) : Prop :=
  Robust 0 (dims s) (pixels s a) (pixels s b) ∧
  Joint (dims s) (pixels s a) (pixels s b) ∧
  wire 0 (dims s) (pixels s a) = 2 ∧ gap 0 Face (dims s) (pixels s b) = 2 ∧
  ExactCost s .xy (pixels s a) xy ∧ ExactCost s .xz (pixels s a) xz

theorem at_entry (j : ℕ) (h : j ≤ 262) :
    let x := get j
    Achieves x.s x.a x.b x.xy x.xz := by
  have v := all_verified (get_mem j h)
  exact ⟨v.robust,v.joint,v.wireEq,v.gapEq,v.xy,v.xz⟩

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem area54 : Achieves ⟨6,9,1⟩ pa pb 0 0 := at_entry 1 (by decide)
theorem area55 : Achieves ⟨5,11,1⟩ sa sb 0 2 := at_entry 2 (by decide)
theorem volume60 : Achieves ⟨6,5,2⟩ ta tb 0 0 := at_entry 5 (by decide)
theorem volume64 : Achieves ⟨8,4,2⟩ va vb 1 2 := at_entry 11 (by decide)
theorem volume70 : Achieves ⟨7,5,2⟩ fa fb 2 2 := at_entry 76 (by decide)
theorem volume72 : Achieves ⟨6,6,2⟩ ca cb 0 1 := at_entry 144 (by decide)

theorem axes64 : NeedsAxes ⟨8,4,2⟩ (pixels ⟨8,4,2⟩ va) 0 :=
  (criteria (k:=0) (get_mem 11 (by decide))).mpr (by decide +kernel)

theorem axes70 : NeedsAxes ⟨7,5,2⟩ (pixels ⟨7,5,2⟩ fa) 1 :=
  (criteria (k:=1) (get_mem 76 (by decide))).mpr (by decide +kernel)

theorem corners72 : 2 ≤ gap 0 Corner (dims ⟨6,6,2⟩) (pixels ⟨6,6,2⟩ cb) :=
  (all_verified (get_mem 144 (by decide))).diagonalSafe.mp (by decide +kernel)

theorem plane_counts : (pixels ⟨6,9,1⟩ pa).card = 27 ∧ (pixels ⟨6,9,1⟩ pb).card = 27 ∧
    (pixels ⟨6,9,1⟩ pa ×ˢ pixels ⟨6,9,1⟩ pa).card = 729 ∧
    (lags (pixels ⟨6,9,1⟩ pa)).card = 173 ∧ (pad ⟨6,9,1⟩).volume = 187 := by
  have v := all_verified (get_mem 1 (by decide))
  rw [card_product]
  exact ⟨v.populationA,v.populationB,congrArg₂ (· * ·) v.populationA v.populationA,
    v.occupiedLags,rfl⟩

end Diffraction.Atlas
