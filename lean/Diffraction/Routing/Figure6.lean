import Diffraction.Routing.Theorem7
import Diffraction.Routing.Counts

/-! Figure 6, interpreted as explicit finite coordinate sets. A pair of
disjoint paths and a two-level barrier establish both edit distances. -/
set_option autoImplicit false
set_option maxRecDepth 8192
noncomputable section
namespace Diffraction.Routing.Figure6
open Finset
abbrev Axis := Fin 3
abbrev Site := Point Axis

def xyz (x y z : ℤ) : Site := fun i => if i = 0 then x else if i = 1 then y else z

@[simp] theorem xyz_x (x y z : ℤ) : xyz x y z 0 = x := rfl
@[simp] theorem xyz_y (x y z : ℤ) : xyz x y z 1 = y := rfl
@[simp] theorem xyz_z (x y z : ℤ) : xyz x y z 2 = z := rfl

def dims := xyz 7 5 2

def voxel (i : ℕ) : Site := xyz (i % 7 : ℕ) (i / 7 % 5 : ℕ) (i / 35 : ℕ)

def pixels (r : ℕ) : Mask Axis :=
  ((range 70).filter fun i => (r >>> i) &&& 1 = 1).image voxel

def A := pixels fa
def B := pixels fb

theorem axes (i : Axis) : i = 0 ∨ i = 1 ∨ i = 2 :=
  (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) i

theorem positive (i : Axis) : 0 < dims i := by
  rcases axes i with rfl | rfl | rfl <;> decide

theorem inside (r : ℕ) : pixels r ⊆ box dims := by
  intro p hp
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
  have hi' := mem_range.mp (mem_filter.mp hi).1
  apply mem_box.mpr
  intro j
  rcases axes j with rfl | rfl | rfl <;> simp only [voxel,dims,xyz_x,xyz_y,xyz_z] <;> omega

theorem volume : A.card = 30 ∧ B.card = 30 := by decide +kernel

private instance faceDec (p q : Site) : Decidable (Face p q) := by
  unfold Face
  infer_instance

private theorem walk {D : Mask Axis} {p q : Site} (l : List Site)
    (path : (p :: (l ++ [q])).IsChain Face) (live : ∀ r ∈ l ++ [q], r ∈ D)
    (start : Reach 0 Face D p) : Reach 0 Face D q := by
  induction l generalizing p with
  | nil =>
    exact .next start (live _ (by simp)) (List.isChain_cons_cons.mp path).1
  | cons r l ih =>
    obtain ⟨adj,tail⟩ := List.isChain_cons_cons.mp path
    exact ih tail (fun t ht => live t (List.mem_cons_of_mem _ ht))
      (.next start (live _ (by simp)) adj)

def line (i j : ℕ) (l : List ℕ) : Mask Axis :=
  (voxel i :: (l.map voxel ++ [voxel j])).toFinset

private theorem cross_line (i j : ℕ) (l : List ℕ) (first : voxel i 0 = 0)
    (last : voxel j 0 + 1 = dims 0)
    (path : (voxel i :: (l.map voxel ++ [voxel j])).IsChain Face) :
    Cross 0 Face dims (line i j l) :=
  ⟨voxel j,walk _ path (fun _ hr => List.mem_toFinset.mpr (List.mem_cons_of_mem _ hr))
    (.start (List.mem_toFinset.mpr List.mem_cons_self) first),last⟩

def upper := line 42 48 [43,8,1,2,3,4,39,46,47]
def lower := line 21 55 [22,15,16,17,24,59,60,53,54]
def bridge := line 0 48 [1,2,3,10,11,46,47]

theorem upper_path : Cross 0 Face dims upper := by
  apply cross_line <;> decide +kernel

theorem lower_path : Cross 0 Face dims lower := by
  apply cross_line <;> decide +kernel

theorem bridge_path : Cross 0 Face dims bridge := by
  apply cross_line <;> decide +kernel

theorem disjoint_paths : upper ⊆ A ∧ lower ⊆ A ∧ Disjoint upper lower := by
  decide +kernel

private theorem extend {P D : Mask Axis} (h : Cross 0 Face dims P) (sub : P ⊆ D) :
    Cross 0 Face dims D := by
  obtain ⟨p,hp,right⟩ := h
  exact ⟨p,hp.mono sub,right⟩

theorem two_paths : 2 ≤ wire 0 dims A := by
  obtain ⟨E,_,he,cut⟩ := wire_spec 0 dims A
  obtain ⟨hu,hl,dis⟩ := disjoint_paths
  by_contra! small
  have meet {P : Mask Axis} (h : Cross 0 Face dims P) (sub : P ⊆ A) :
      ∃ p ∈ P, p ∈ E := by
    by_contra! empty
    exact cut (extend h (subset_sdiff.mpr ⟨sub,disjoint_left.mpr empty⟩))
  obtain ⟨p,hp,ep⟩ := meet upper_path hu
  obtain ⟨q,hq,eq⟩ := meet lower_path hl
  exact disjoint_iff_ne.mp dis p hp q hq (card_le_one.mp (by omega) p ep q eq)

def repairs : Mask Axis := {xyz 0 0 0,xyz 2 0 0}

theorem two_repairs : gap 0 Face dims B ≤ 2 := by
  have path : ConnectedWith 0 Face dims (free Axis) B 2 := by
    unfold ConnectedWith
    rw [scope_free, inter_eq_left.mpr (show B ⊆ box dims from inside fb)]
    refine ⟨repairs,?_,by decide +kernel,extend bridge_path ?_⟩
    · decide +kernel
    · decide +kernel
  exact path.lower

private def left : Mask Axis := A.filter fun p => p 0 = 0

theorem left_contacts : left = {xyz 0 1 1,xyz 0 3 0} := by decide +kernel

theorem two_cuts : wire 0 dims A ≤ 2 := by
  have cut : ¬ Cross 0 Face dims (A \ left) := by
    rintro ⟨p,hp,right⟩
    clear right
    induction hp with
    | start mem initial =>
      have h := mem_sdiff.mp mem
      exact h.2 (mem_filter.mpr ⟨h.1,initial⟩)
    | next _ _ _ ih => exact ih
  exact (wire_le (filter_subset _ _) cut).trans (by decide +kernel)

private def one (p : Site) : Prop :=
  p 0 ≤ 1 ∨ (p 0 = 2 ∧ 2 ≤ p 1) ∨ (p 0 = 3 ∧ p 1 = 3)

private def zero (p : Site) : Prop :=
  p 0 = 0 ∧ ((p 1 = 1 ∧ p 2 = 1) ∨ (p 1 = 3 ∧ p 2 = 0))

private theorem B_sections : ∀ p ∈ B,
    (p 0 = 0 → ((p 1 = 1 ∧ p 2 = 1) ∨ (p 1 = 3 ∧ p 2 = 0))) ∧
    (p 0 = 1 → ¬((p 1 = 1 ∧ p 2 = 1) ∨ (p 1 = 3 ∧ p 2 = 0))) ∧
    (p 0 = 2 → 2 ≤ p 1) ∧ (p 0 = 3 → (p 1 ≤ 1 ∨ p 1 = 3)) ∧
    (p 0 = 4 → p 1 ≠ 3) := by decide +kernel

private theorem face_xy {p q : Site} (adj : Face p q) :
    (p 0 ≤ q 0+1 ∧ q 0 ≤ p 0+1) ∧
    (p 1 ≤ q 1+1 ∧ q 1 ≤ p 1+1) ∧
    (p 0 ≠ q 0 → q 1 = p 1 ∧ q 2 = p 2) := by
  refine ⟨(face_corner adj).2 0,(face_corner adj).2 1,?_⟩
  obtain ⟨i,_,rest⟩ := adj
  intro ne
  have h : i = 0 := by_contra fun h => ne (rest 0 (Ne.symm h)).symm
  subst i
  exact ⟨rest 1 (by decide),rest 2 (by decide)⟩

private theorem wall {E : Mask Axis} (small : E.card ≤ 1) {p : Site}
    (h : Reach 0 Face (B ∪ E) p) :
    zero p ∨ (one p ∧ ∃ z ∈ E, one z) := by
  induction h with
  | @start p mem e =>
    rcases mem_union.mp mem with old | new
    · exact .inl ⟨e,(B_sections p old).1 e⟩
    · have hp : one p := .inl (by omega)
      exact .inr ⟨hp,p,new,hp⟩
  | @next p q _ mem adj ih =>
    have prox := face_xy adj
    rcases ih with hp | ⟨hp,z,hz,oz⟩
    · unfold zero at hp
      rcases mem_union.mp mem with old | new
      · left
        have hq := B_sections q old
        unfold zero
        have nonneg := (mem_box.mp (inside fb old) 0).1
        omega
      · have hq : one q := .inl (by omega)
        exact .inr ⟨hq,q,new,hq⟩
    · right
      refine ⟨?_,z,hz,oz⟩
      rcases mem_union.mp mem with old | new
      · have hq := B_sections q old
        unfold one at *
        omega
      · exact card_le_one.mp small z hz q new ▸ oz

theorem needs_two : 2 ≤ gap 0 Face dims B := by
  have valid : Valid 0 dims (free Axis) := ⟨positive,rfl,fun _ _ h => by cases h⟩
  have conn := gapIn_spec (step:=Face) valid B (fun h => h)
  unfold ConnectedWith at conn
  rw [scope_free, inter_eq_left.mpr (show B ⊆ box dims from inside fb)] at conn
  obtain ⟨E,_,cost,p,reach,exit⟩ := conn
  unfold gap
  rw [← cost]
  by_contra! h
  have endPoint : p 0 + 1 = 7 := exit
  have barrier := wall (by omega : E.card ≤ 1) reach
  unfold zero one at barrier
  omega

theorem base_distances : wire 0 dims A = 2 ∧ gap 0 Face dims B = 2 :=
  ⟨le_antisymm two_cuts two_paths,le_antisymm two_repairs needs_two⟩

end Diffraction.Routing.Figure6

