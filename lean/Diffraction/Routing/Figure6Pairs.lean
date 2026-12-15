import Diffraction.Routing.PairTests
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Powerset

/-! Relate the two-index recursion to the two-element subsets of the
physical box. A subset toggles the occupation of exactly its members. -/
set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace Diffraction.Routing.Figure6
open Finset

def flipped (D E : Mask Axis) : Mask Axis := (D \ E) ∪ (E \ D)

def editPairs := (box dims).powersetCard 2

def qualifying (P : Mask Axis → Prop) : Finset (Mask Axis) := by
  classical
  exact editPairs.filter P

theorem mem_qualifying {P : Mask Axis → Prop} {E : Mask Axis} :
    E ∈ qualifying P ↔ (E ⊆ box dims ∧ E.card = 2) ∧ P E := by
  simp only [qualifying,editPairs,mem_filter,mem_powersetCard]

private theorem voxel_inj : Function.Injective voxel := by
  intro i j e
  exact (Enumeration.Grid.pos_voxel layout i).symm.trans
    ((congrArg (Enumeration.Grid.pos layout) e).trans (Enumeration.Grid.pos_voxel layout j))

private theorem sorted {E : Mask Axis} (sub : E ⊆ box dims) (n : E.card = 2) :
    ∃ i j : ℕ, i < j ∧ j < 70 ∧ {voxel i,voxel j} = E := by
  obtain ⟨p,q,ne,rfl⟩ := card_eq_two.mp n
  have hp : p ∈ box (Enumeration.Grid.dims layout) := sub (by simp)
  have hq : q ∈ box (Enumeration.Grid.dims layout) := sub (by simp)
  have p' := Enumeration.Grid.voxel_pos hp
  have q' := Enumeration.Grid.voxel_pos hq
  rcases lt_or_gt_of_ne (mt (Enumeration.Grid.pos_inj hp hq) ne) with h | h
  · refine ⟨_,_,h,Enumeration.Grid.pos_lt hq,?_⟩
    rw [show voxel _ = p from p',show voxel _ = q from q']
  · refine ⟨_,_,h,Enumeration.Grid.pos_lt hp,?_⟩
    rw [show voxel _ = p from p',show voxel _ = q from q',pair_comm]

private theorem unique {i j k l : ℕ} (ij : i < j) (kl : k < l)
    (e : ({voxel i,voxel j} : Mask Axis) = {voxel k,voxel l}) :
    i = k ∧ j = l := by
  have a : voxel i ∈ ({voxel k,voxel l} : Mask Axis) := by rw [← e]; simp
  have b : voxel j ∈ ({voxel k,voxel l} : Mask Axis) := by rw [← e]; simp
  simp only [mem_insert,mem_singleton,voxel_inj.eq_iff] at a b
  omega

/-- Each unordered edit set is reached once, regardless of the predicate. -/
theorem pair_count_iff (P : Mask Axis → Prop) (f : ℕ → ℕ → Bool)
    (test : ∀ i j : ℕ, i < j → j < 70 → (f i j = true ↔ P {voxel i,voxel j})) :
    pairs f 70 = (qualifying P).card := by
  let t := fun j => (range j).filter (fun i => f i j)
  rw [pairs_eq,← card_sigma (σ:=fun _ => ℕ) (range 70) t]
  apply card_bij (fun v _ => {voxel v.2,voxel v.1})
  · rintro ⟨j,i⟩ h
    simp only [mem_sigma,mem_filter,mem_range,t] at h
    have hj : voxel j ∈ box dims := Enumeration.Grid.voxel_mem (s:=layout) h.1
    have hi : voxel i ∈ box dims := Enumeration.Grid.voxel_mem (s:=layout) (h.2.1.trans h.1)
    refine mem_qualifying.mpr ⟨⟨?_,?_⟩,(test i j h.2.1 h.1).mp h.2.2⟩
    · exact insert_subset hi (singleton_subset_iff.mpr hj)
    · exact card_eq_two.mpr ⟨_,_,voxel_inj.ne h.2.1.ne,rfl⟩
  · rintro ⟨j,i⟩ h ⟨l,k⟩ g eq
    simp only [mem_sigma,mem_filter,mem_range,t] at h g
    obtain ⟨rfl,rfl⟩ := unique h.2.1 g.2.1 eq
    rfl
  · intro E hE
    obtain ⟨⟨sub,n⟩,ok⟩ := mem_qualifying.mp hE
    obtain ⟨i,j,ij,hj,rfl⟩ := sorted sub n
    refine ⟨⟨j,i⟩,?_,rfl⟩
    exact mem_sigma.mpr ⟨mem_range.mpr hj,mem_filter.mpr
      ⟨mem_range.mpr ij,(test i j ij hj).mpr ok⟩⟩

theorem total_pairs : editPairs.card = 2415 := by
  have h := pair_count_iff (fun _ => True) (fun _ _ => true) (by simp)
  rw [show qualifying (fun _ => True) = editPairs by simp [qualifying]] at h
  exact h.symm.trans pair_count

theorem double_sites (b i j : ℕ) (ij : i < j) (hj : j < 70) :
    pixels (double b i j) = flipped (pixels b) {voxel i,voxel j} := by
  rw [double,pixels_toggle _ _ hj,pixels_toggle _ _ (ij.trans hj)]
  have ne := voxel_inj.ne ij.ne
  ext p
  simp only [mem_toggle,flipped,mem_union,mem_sdiff,mem_insert,mem_singleton]
  by_cases h : p = voxel i
  · subst p
    simp [ne]
  by_cases g : p = voxel j <;> simp [h,g,Ne.symm ne]

theorem broken_sites :
    (qualifying (fun E => ¬ Cross 0 Face dims (flipped A E))).card = 55 := by
  refine (pair_count_iff _ (fun i j => !Atlas.test layout .face (double fa i j)) ?_).symm.trans
    broken_cert
  intro i j ij hj
  rw [← show pixels (double fa i j) = flipped A _ from double_sites fa i j ij hj]
  rw [Bool.not_eq_true',Bool.eq_false_iff]
  exact not_congr (Atlas.test_iff routing_ok)

theorem bridged_sites :
    (qualifying (fun E => Cross 0 Face dims (flipped B E))).card = 49 := by
  refine (pair_count_iff _ (fun i j => Atlas.test layout .face (double fb i j)) ?_).symm.trans
    bridged_cert
  intro i j ij hj
  rw [← show pixels (double fb i j) = flipped B _ from double_sites fb i j ij hj]
  exact Atlas.test_iff routing_ok

end Diffraction.Routing.Figure6

