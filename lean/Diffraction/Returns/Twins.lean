import Diffraction.Returns.Labels
import Diffraction.Returns.Histogram

set_option autoImplicit false
noncomputable section
namespace Diffraction.Returns
open General AddMonoidAlgebra Finset
open scoped Pointwise


/-! The explicit list of all positive ties will have one clean pair and
a twelve-element family. This file verifies the listed equalities using
the full (unreduced) products. Exhaustiveness is proved separately. -/

def four (j : ℕ) : Pattern := {2*j, 2*j+1, 2*j+25, 2*j+30}
def second (j : ℕ) : Pattern := if j = 12 then ∅ else four j
def first (j : ℕ) : Pattern := if j = 12 then ∅ else four (11-j)
def removed := (range 13).image (fun j => (true,second j))
def uniqueSet := labels 4 \ removed

theorem four_size (j : ℕ) : (four j).card = 4 := by
  simp [four,card_insert_of_notMem]

theorem four_legal {j : ℕ} (h : j < 12) : Legal (four j) := by
  simp [Legal,four]
  omega

theorem four_inj : Function.Injective four := by
  intro i j e
  have h : 2*i ∈ four j := e ▸ (show 2*i ∈ four i by simp [four])
  have l : 2*j ∈ four i := e.symm ▸ (show 2*j ∈ four j by simp [four])
  simp only [four,mem_insert,mem_singleton] at h l
  omega

theorem twin_valid {j : ℕ} (hj : j < 13) :
    (false,first j) ∈ labels 4 ∧ (true,second j) ∈ labels 4 ∧
    (first j).card = (second j).card := by
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with e|e
  · simp [e,first,second,label_iff,Legal]
  simp only [label_iff,first,second,show j ≠ 12 by omega,↓reduceIte,four_size,le_refl,and_true]
  exact ⟨four_legal (by omega),four_legal e⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem twin_products : ∀ j ∈ range 13,
    full (paint false (first j)) = full (paint true (second j)) := by
  decide +kernel

theorem twin_light {j : ℕ} (hj : j < 13) : sameLight (false,first j) (true,second j) := by
  obtain ⟨a,b,_⟩ := twin_valid hj
  exact (full_iff (legal_image a) (legal_image b)).mpr (twin_products j (mem_range.mpr hj))

theorem twin_key {j : ℕ} (hj : j < 13) : reading (false,first j) = reading (true,second j) := by
  obtain ⟨a,b,_⟩ := twin_valid hj
  exact reading_eq a b (twin_light hj)

theorem second_inj : Function.Injective second := by
  intro i j e
  by_cases a : i = 12 <;> by_cases b : j = 12
  · exact a.trans b.symm
  · have c := congrArg Finset.card e
    simp [second,a,b,four_size] at c
  · have c := congrArg Finset.card e
    simp [second,a,b,four_size] at c
  · exact four_inj (by simpa [second,a,b] using e)

theorem removed_card : removed.card = 13 := by
  rw [removed,card_image_of_injective,card_range]
  exact fun _ _ eq => second_inj (congrArg Prod.snd eq)

theorem removed_subset : removed ⊆ labels 4 := by
  intro c hc
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hc
  exact (twin_valid (mem_range.mp hj)).2.1

private theorem excluded_card {α : Type*} [DecidableEq α] {A B : Finset α}
    (small : B ⊆ A) (ha : A.card = 685082) (hb : B.card = 13) :
    (A \ B).card = 685069 := by
  rw [card_sdiff_of_subset small,ha,hb]

theorem unique_card : uniqueSet.card = 685069 :=
  excluded_card removed_subset size_four removed_card

end Diffraction.Returns
