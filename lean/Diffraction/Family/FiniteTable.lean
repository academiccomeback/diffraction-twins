import Diffraction.Family.Representatives
import Diffraction.Family.Rounded
import Diffraction.Family.RowRecord
import Diffraction.Family.Four80
import Diffraction.Family.Four81

/-! The finite three-row table. At its minimum width each pair comes
from the explicit family by a common choice of coordinate reflections. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Family
open General Three Packed

private theorem checks : Band Packed.Group 43 82 :=
  (Band.join (Band.join (Band.join (Band.join (Band.join (Band.single (q := Packed.Group) (a := 43) checkedFour43)
    (Band.single (q := Packed.Group) (a := 44) checkedFour44))
    (Band.join (Band.single (q := Packed.Group) (a := 45) checkedFour45)
    (Band.single (q := Packed.Group) (a := 46) checkedFour46)))
    (Band.join (Band.join (Band.single (q := Packed.Group) (a := 47) checkedFour47)
    (Band.single (q := Packed.Group) (a := 48) checkedFour48))
    (Band.join (Band.single (q := Packed.Group) (a := 49) checkedFour49)
    (Band.join (Band.single (q := Packed.Group) (a := 50) checkedFour50)
    (Band.single (q := Packed.Group) (a := 51) checkedFour51)))))
    (Band.join (Band.join (Band.join (Band.single (q := Packed.Group) (a := 52) checkedFour52)
    (Band.single (q := Packed.Group) (a := 53) checkedFour53))
    (Band.join (Band.single (q := Packed.Group) (a := 54) checkedFour54)
    (Band.join (Band.single (q := Packed.Group) (a := 55) checkedFour55)
    (Band.single (q := Packed.Group) (a := 56) checkedFour56))))
    (Band.join (Band.join (Band.single (q := Packed.Group) (a := 57) checkedFour57)
    (Band.single (q := Packed.Group) (a := 58) checkedFour58))
    (Band.join (Band.single (q := Packed.Group) (a := 59) checkedFour59)
    (Band.join (Band.single (q := Packed.Group) (a := 60) checkedFour60)
    (Band.single (q := Packed.Group) (a := 61) checkedFour61))))))
    (Band.join (Band.join (Band.join (Band.join (Band.single (q := Packed.Group) (a := 62) checkedFour62)
    (Band.single (q := Packed.Group) (a := 63) checkedFour63))
    (Band.join (Band.single (q := Packed.Group) (a := 64) checkedFour64)
    (Band.join (Band.single (q := Packed.Group) (a := 65) checkedFour65)
    (Band.single (q := Packed.Group) (a := 66) checkedFour66))))
    (Band.join (Band.join (Band.single (q := Packed.Group) (a := 67) checkedFour67)
    (Band.single (q := Packed.Group) (a := 68) checkedFour68))
    (Band.join (Band.single (q := Packed.Group) (a := 69) checkedFour69)
    (Band.join (Band.single (q := Packed.Group) (a := 70) checkedFour70)
    (Band.single (q := Packed.Group) (a := 71) checkedFour71)))))
    (Band.join (Band.join (Band.join (Band.single (q := Packed.Group) (a := 72) checkedFour72)
    (Band.single (q := Packed.Group) (a := 73) checkedFour73))
    (Band.join (Band.single (q := Packed.Group) (a := 74) checkedFour74)
    (Band.join (Band.single (q := Packed.Group) (a := 75) checkedFour75)
    (Band.single (q := Packed.Group) (a := 76) checkedFour76))))
    (Band.join (Band.join (Band.single (q := Packed.Group) (a := 77) checkedFour77)
    (Band.single (q := Packed.Group) (a := 78) checkedFour78))
    (Band.join (Band.single (q := Packed.Group) (a := 79) checkedFour79)
    (Band.join (Band.single (q := Packed.Group) (a := 80) checkedFour80)
    (Band.single (q := Packed.Group) (a := 81) checkedFour81)))))))

theorem finite_class {w g : ℕ} {p q : XY} (a : Admissible w g p q)
    (hg : 0 < g) (hg' : g ≤ 11) (hw : w = W g) :
    SameClass w p q (A 1 g) (B 1 g) := by
  have h : w = 7*g+5 := hw.trans (finite_width g hg hg')
  rw [h] at a ⊢
  exact class_of_match a (width_example g) hg (finite_code a hg hg' le_rfl checks)
    (finite_code (width_example g) hg hg' le_rfl checks)

theorem finite_table (g : ℕ) (hg : 0 < g) (hg' : g ≤ 11) :
    W g = 7*g+5 ∧ Admissible (W g) g (A 1 g) (B 1 g) ∧
    ∀ p q, Admissible (W g) g p q → SameClass (W g) p q (A 1 g) (B 1 g) :=
  ⟨finite_width g hg hg',by rw [finite_width g hg hg']; exact width_example g,
    fun _ _ h => finite_class h hg hg' rfl⟩

theorem finite_orientations (g : ℕ) (hg : 0 < g) (hg' : g ≤ 11) :
    ordered (W g) g = {(A 1 g,B 1 g),(reflectX (W g) (A 1 g),reflectX (W g) (B 1 g))} ∧
    (ordered (W g) g).ncard = 2 := by
  have ht := finite_table g hg hg'
  have hw := ht.1
  rw [hw] at ht ⊢
  exact ⟨ordered_set ht.2.2,ordered_two ht.2.2⟩

theorem orientation_total :
    ∑ g ∈ Finset.Icc 1 11, (ordered (W g) g).ncard = 22 := by
  trans ∑ _ ∈ Finset.Icc 1 11, (2:ℕ)
  · apply Finset.sum_congr rfl
    intro g h
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp h
    exact (finite_orientations g lo hi).2
  · decide +kernel

/-- The mathematical count matches the recorded final count in every job. -/
theorem finite_hits (r : RowRecord.Record) (hr : r ∈ RowRecord.recorded) :
    (ordered r.w r.g).ncard = r.hits := by
  have hm : (r.w,r.g) ∈ RowRecord.requested := by
    rw [← RowRecord.coverage.1]
    exact List.mem_map_of_mem hr
  obtain ⟨lo,hi,_,up⟩ := RowRecord.mem_requested.mp hm
  have recHits : r.hits = if r.w = 7*r.g+5 then 2 else 0 :=
    eq_of_beq (List.all_eq_true.mp RowRecord.instrumentation.2.2.2.2 r hr)
  rw [recHits]
  split
  · next h =>
    have h' := (finite_orientations r.g lo hi).2
    rw [finite_width r.g lo hi,← h] at h'
    exact h'
  · next h =>
    have no : ordered r.w r.g = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro z hz
      have lower := width_min hz.1
      rw [finite_width r.g lo hi] at lower
      exact h (le_antisymm up lower)
    rw [no,Set.ncard_empty]

theorem all_hits :
    (RowRecord.requested.map fun z => (ordered z.1 z.2).ncard).sum = 22 := by
  rw [← RowRecord.coverage.1,List.map_map]
  refine Eq.trans (congrArg List.sum ?_) RowRecord.instrumentation.2.2.2.1
  apply List.map_congr_left
  intro r hr
  exact finite_hits r hr

end Diffraction.Family
