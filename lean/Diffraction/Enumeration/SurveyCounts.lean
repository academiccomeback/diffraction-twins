import Diffraction.Enumeration.Survey

/-! The count table interpreted on actual coordinate sets. The finite
families of pairs and classes are characterized by mem_pairs and
mem_classes. All tests in this table refer to geometric paths. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Enumeration.Survey
open Manifest Grid Routing Finset
open Atlas (Entry NeedsAxes)
open scoped Classical

variable {n : ℕ}

theorem bySize_nodup (n : ℕ) : (Atlas.bySize n).Nodup :=
  (List.Nodup.of_map Entry.id Atlas.distinct_entries).filter _

theorem class_card (n : ℕ) : (classes n).card = (Atlas.bySize n).length := by
  refine (card_image_iff.mpr ?_).trans (List.toFinset_card_of_nodup (bySize_nodup n))
  intro x hx y hy e
  exact orbit_inj (mem_bySize.mp hx).1 (mem_bySize.mp hy).1 e

theorem pair_card (n : ℕ) :
    (pairs n).card = ((Atlas.bySize n).map Entry.orbit).sum := by
  rw [pairs,card_biUnion,← List.sum_toFinset _ (bySize_nodup n)]
  · exact sum_congr rfl fun _ h => orbit_card (mem_bySize.mp h).1
  intro x hx y hy ne
  exact disjoint_left.mpr fun u xu yu => ne
    (disjoint (mem_bySize.mp hx).1 (mem_bySize.mp hy).1 xu yu)

def countClasses (n : ℕ) (p : Pair → Prop) :=
  ((classes n).filter (fun T => ∀ u ∈ T, p u)).card

theorem count_classes (p : Pair → Prop) (check : Entry → Bool)
    (e : ∀ x ∈ Atlas.entries, ∀ u ∈ orbit x, (p u ↔ check x = true)) :
    countClasses n p = ((Atlas.bySize n).filter check).length := by
  have eq : (classes n).filter (fun T => ∀ u ∈ T, p u) =
      ((Atlas.bySize n).filter check).toFinset.image orbit := by
    ext T
    constructor
    · intro hT
      obtain ⟨ht,k⟩ := mem_filter.mp hT
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
      have h := (mem_bySize.mp hx).1
      have ok := (e x h _ (base_mem h)).mp (k _ (base_mem h))
      exact mem_image.mpr ⟨x,List.mem_toFinset.mpr
        (List.mem_filter.mpr ⟨List.mem_toFinset.mp hx,ok⟩),rfl⟩
    · intro hT
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hT
      obtain ⟨ht,k⟩ := List.mem_filter.mp (List.mem_toFinset.mp hx)
      have h := List.mem_toFinset.mpr ht
      exact mem_filter.mpr ⟨mem_image.mpr ⟨x,h,rfl⟩,
        fun u hu => (e _ (mem_bySize.mp h).1 u hu).mpr k⟩
  rw [countClasses,eq]
  refine (card_image_iff.mpr ?_).trans
    (List.toFinset_card_of_nodup ((bySize_nodup n).filter check))
  have incl : ((Atlas.bySize n).filter check).toFinset ⊆ (Atlas.bySize n).toFinset :=
    fun _ h => List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp h)).1
  intro x hx y hy h
  exact orbit_inj (mem_bySize.mp (incl hx)).1 (mem_bySize.mp (incl hy)).1 h

def statistics (n : ℕ) : Atlas.Counts :=
  ⟨(classes n).card,(pairs n).card,
   countClasses n (fun u => NeedsAxes u.s u.A 0),
   countClasses n (fun u => NeedsAxes u.s u.A 1),
   countClasses n (fun u => ¬ Cross 0 Corner (dims u.s) u.B),
   countClasses n (fun u => 2 ≤ gap 0 Corner (dims u.s) u.B)⟩

theorem statistics_eq (n : ℕ) : statistics n = Atlas.census n := by
  have details {x : Entry} (hx : x ∈ Atlas.entries) {u : Pair} (h : u ∈ orbit x) :
      Orientation u.s u.A u.B x := by
    obtain ⟨ha,hb,e⟩ := (mem_orbit hx).mp h
    exact orientation e ha hb
  have axes (k : ℕ) :
      countClasses n (fun u => NeedsAxes u.s u.A k) =
      ((Atlas.bySize n).filter fun x => k < x.xy && k < x.xz).length := by
    apply count_classes
    intro x hx u h
    rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
    exact (details hx h).axes k
  have off :
      countClasses n (fun u => ¬ Cross 0 Corner (dims u.s) u.B) =
      ((Atlas.bySize n).filter fun x => !x.corners).length := by
    apply count_classes
    intro x hx u h
    rw [Bool.not_eq_true',Bool.eq_false_iff]
    exact not_congr (details hx h).diagonal.symm
  have safe :
      countClasses n (fun u => 2 ≤ gap 0 Corner (dims u.s) u.B) =
      ((Atlas.bySize n).filter fun x => x.cornerSafe).length :=
    count_classes _ _ (fun _ hx _ h => (details hx h).diagonalSafe.symm)
  rw [statistics,class_card,pair_card,axes,axes,off,safe]
  rfl

theorem table :
    [54,55,60,64,66,70,72].map statistics =
    [⟨1,4,0,0,0,0⟩,⟨1,4,0,0,0,0⟩,⟨4,16,0,0,0,0⟩,⟨8,46,1,0,0,0⟩,
     ⟨1,4,0,0,1,0⟩,⟨66,508,47,1,0,0⟩,⟨181,1324,44,0,3,1⟩] := by
  rw [funext statistics_eq]
  exact Atlas.table

theorem no_other_sizes {n : ℕ} (cert : Exhaustive) {u : Pair} (h : Valid n u) :
    n ∈ [54,55,60,64,66,70,72] := by
  obtain ⟨x,hx,_⟩ := mem_biUnion.mp ((mem_pairs cert).mpr h)
  obtain ⟨hx,vol⟩ := mem_bySize.mp hx
  rw [← vol]
  exact List.contains_iff_mem.mp (List.all_eq_true.mp Atlas.partition x hx)

theorem totals :
    (Atlas.volumes.map fun n => (classes n).card).sum = 262 ∧
    (Atlas.volumes.map fun n => (pairs n).card).sum = 1906 := by
  have counts : ((Atlas.volumes.map statistics).map Atlas.Counts.classes).sum = 262 := by
    rw [Atlas.volumes,table]
    decide
  have oriented : ((Atlas.volumes.map statistics).map Atlas.Counts.orientations).sum = 1906 := by
    rw [Atlas.volumes,table]
    decide
  rw [List.map_map] at counts oriented
  exact ⟨counts,oriented⟩

end Diffraction.Enumeration.Survey

