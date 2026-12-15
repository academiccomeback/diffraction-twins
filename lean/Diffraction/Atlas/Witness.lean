import Diffraction.Atlas.Edges
import Diffraction.Atlas.Hist

set_option autoImplicit false
noncomputable section
namespace Diffraction.Atlas
open Finset Routing

open Enumeration Enumeration.Manifest Enumeration.Grid


/-! Disjoint crossing paths give a lower bound against arbitrary deletions.
The cut and repair stored with every representative are upper witnesses. -/
variable {s : Shape} {a b e k : ℕ} {r : Rule}

theorem path_pair (g : graphs s = true) (p : positive s = true) (h : liveTwo s a e = true) :
    2 ≤ wire 0 (dims s) (pixels s a) := by
  rw [liveTwo,Bool.and_eq_true,test_iff g,test_iff g] at h
  apply (wire_iff (pos_ok p) (inside _ _)).mpr
  intro q _
  by_cases y : q ∈ pixels s e
  · apply enlarge h.2
    intro u hu
    obtain ⟨hu,ne⟩ := mem_remove.mp hu
    exact mem_erase.mpr ⟨fun eq => ne (eq.symm ▸ y),hu⟩
  apply enlarge h.1
  intro u hu
  obtain ⟨hu,mem⟩ := in_and.mp hu
  exact mem_erase.mpr ⟨fun eq => y (eq ▸ mem),hu⟩

theorem cut_valid (g : graphs s = true) (h : sever s a e = true) :
    pixels s e ⊆ pixels s a ∧ (pixels s e).card = 2 ∧
    ¬ Cross 0 Face (dims s) (pixels s a \ pixels s e) := by
  simp only [sever,Bool.and_eq_true,beq_iff_eq,mass_ok,Bool.not_eq_true'] at h
  obtain ⟨⟨card,sub⟩,dead⟩ := h
  have incl : pixels s e ⊆ pixels s a := by
    intro p hp
    have t : p ∈ pixels s (a &&& e) := by rwa [sub]
    exact (in_and.mp t).1
  refine ⟨incl,card,fun live => ?_⟩
  have H : test s .face (a ^^^ e) = true := (test_iff g).mpr (enlarge live (by
    intro p hp
    exact in_xor.mpr (.inl (mem_sdiff.mp hp))))
  simp [H] at dead

theorem repair_valid (g : graphs s = true) (h : repair s b e = true) :
    pixels s e ⊆ box (dims s) \ pixels s b ∧ (pixels s e).card = 2 ∧
    Cross 0 Face (dims s) (pixels s b ∪ pixels s e) := by
  simp only [repair,Bool.and_eq_true,beq_iff_eq,mass_ok,test_iff g] at h
  obtain ⟨⟨card,dis⟩,path⟩ := h
  refine ⟨?_,card,enlarge path (fun _ hu => mem_union.mpr (in_or.mp hu))⟩
  intro p hp
  exact mem_sdiff.mpr ⟨inside _ _ hp,fun mem => by
    have bad : p ∈ pixels s (b &&& e) := in_and.mpr ⟨mem,hp⟩
    simp [dis,mem_pixels] at bad⟩

theorem gap_two (g : graphs s = true) (p : positive s = true) (h : can s .face b 1 = false)
    (path : repair s b e = true) :
    gap 0 Face (dims s) (pixels s b) = 2 := by
  obtain ⟨he,n,c⟩ := repair_valid g path
  have good : Budget s .face (pixels s b) 2 := ⟨_,he.trans sdiff_subset,n.le,c⟩
  have cost := exact_cost g ((can_iff g).mpr good) (.inr h)
  exact cost.gap_eq p (inside _ _) (fun f => f)

theorem exactAt_sound (g : graphs s = true) (h : exactAt s r a k = true) :
    ExactCost s r (pixels s a) k := by
  simp only [exactAt,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,Bool.not_eq_true'] at h
  exact exact_cost g h.1 h.2

theorem corner_proof (g : graphs s = true) (p : positive s = true) :
    (!can s .corner b 1) = true ↔ 2 ≤ gap 0 Corner (dims s) (pixels s b) := by
  rw [Bool.not_eq_true',Bool.eq_false_iff,Ne,can_iff g]
  change ¬ Budget s .corner (pixels s b) 1 ↔ _
  rw [budget_gap (r:=.corner) p (inside _ _) (fun h => face_corner h)]
  change ¬ gap 0 Corner (dims s) (pixels s b) ≤ 1 ↔ _
  omega

end Diffraction.Atlas
