import Diffraction.Atlas.P25Count
import Diffraction.Atlas.P25Lower

/-! A block can be a single site or a site tied to its central reflection.
Use the empty tie mask for identical outputs, the contact mask for
inverted outputs, and the entire board for their intersection. -/
set_option autoImplicit false
namespace Diffraction.Atlas.P25
open Finset Routing Enumeration Enumeration.Manifest Enumeration.Grid

def bundle (s : Shape) (u i : ℕ) :=
  if u.testBit i then bit i ||| bit (Matrix.flip s i) else bit i

def groups (s : Shape) (u : ℕ) :=
  ((List.range s.volume).map (bundle s u)).eraseDups

def goodGroups (s : Shape) (u : ℕ) :=
  legal s (groups s u) && joined (groups s u) == board s

def reverseBits (s : Shape) (v : ℕ) :=
  marks s.volume fun i => v.testBit (Matrix.flip s i)

noncomputable section
variable {s : Shape} {a b i j g u : ℕ} {A B : Routing.Mask Axis}

def Tied (s : Shape) (u : ℕ) (A : Routing.Mask Axis) : Prop :=
  ∀ p ∈ pixels s u, p ∈ A ↔ mirror (dims s) p ∈ A

theorem tied_ends (ha : A ⊆ box (dims s)) :
    Tied s (boundary s) A ↔ Match 0 (dims s) A (inverted (dims s) A) := by
  unfold Tied Match
  simp only [boundary,in_or,left_iff,right_iff,in_mirror]
  constructor
  · intro h p t
    by_cases hp : p ∈ box (dims s)
    · exact h p (t.imp (fun q => ⟨hp,q⟩) (fun q => ⟨hp,q⟩))
    · exact iff_of_false (fun a => hp (ha a))
        (fun b => hp (inverted_inside ha (in_mirror.mpr b)))
  · intro h p t
    exact h p (t.imp And.right And.right)

theorem tied_board (ha : A ⊆ box (dims s)) :
    Tied s (board s) A ↔ A = inverted (dims s) A := by
  constructor
  · intro h
    ext p
    by_cases hp : p ∈ box (dims s)
    · rw [in_mirror]
      exact h p (board_bits.mpr hp)
    · exact iff_of_false (fun a => hp (ha a)) (fun b => hp (inverted_inside ha b))
  · intro h p _
    exact (Finset.ext_iff.mp h p).trans in_mirror

theorem free_groups (ok : goodGroups s u = true) :
    Free s (groups s u) A ↔ A ⊆ box (dims s) ∧ Tied s u A := by
  have panel_eq : panel s (groups s u) = box (dims s) := by
    rw [panel,beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp ok).2]
    ext p
    exact board_bits
  rw [Free,panel_eq]
  apply and_congr_right
  intro _
  constructor
  · intro h p hp
    have inBox := inside _ _ hp
    have posp := pos_lt inBox
    have present := (lit inBox).mp hp
    have mem : bundle s u (pos s p) ∈ groups s u :=
      List.mem_eraseDups.mpr (List.mem_map.mpr ⟨_,List.mem_range.mpr posp,rfl⟩)
    specialize h _ mem
    have both (q : Point Axis) : q ∈ pixels s (bundle s u (pos s p)) ↔
        q = p ∨ q = mirror (dims s) p := by
      rw [bundle,if_pos present,in_or,pixels_one posp,pixels_one (Matrix.flip_lt posp),
        Matrix.flip_voxel posp,voxel_pos inBox,mem_singleton,mem_singleton]
    have a := (both p).mpr (.inl rfl)
    have b := (both (mirror (dims s) p)).mpr (.inr rfl)
    rcases h with m | no
    · exact iff_of_true (m a) (m b)
    · exact iff_of_false (disjoint_left.mp no a) (disjoint_left.mp no b)
  · intro h g hg
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hg)
    have hj' := List.mem_range.mp hj
    have yes (q : Point Axis) (hq : q ∈ pixels s (bundle s u j)) :
        q ∈ A ↔ voxel s j ∈ A := by
      unfold bundle at hq
      split at hq
      · next lit =>
        rw [in_or,pixels_one hj',pixels_one (Matrix.flip_lt hj'),Matrix.flip_voxel hj',
          mem_singleton,mem_singleton] at hq
        rcases hq with rfl | rfl
        · rfl
        · exact (h _ ((voxel_pixels hj').mpr lit)).symm
      · rw [pixels_one hj',mem_singleton] at hq
        rw [hq]
    by_cases e : voxel s j ∈ A
    · exact .inl (fun _ hq => (yes _ hq).mpr e)
    · exact .inr (disjoint_left.mpr (fun _ hq a => e ((yes _ hq).mp a)))

def masks (s : Shape) (a b u i j : ℕ) : Set (Routing.Mask Axis) :=
  {A | A ⊆ box (dims s) ∧ Tied s u A ∧
    distance (pixels s a) A ≤ i ∧ distance (pixels s b) A ≤ j}

theorem masks_finite (s : Shape) (a b u i j : ℕ) : (masks s a b u i j).Finite :=
  (box (dims s)).powerset.finite_toSet.subset (fun _ h => mem_powerset.mpr h.1)

theorem masks_card (ok : goodGroups s u = true) (a b i j : ℕ) :
    (masks s a b u i j).ncard = ways s a b (groups s u) i j := by
  have both := Bool.and_eq_true _ _ |>.mp ok
  rw [← family_card both.1]
  congr 1
  ext A
  have panel_eq : panel s (groups s u) = box (dims s) := by
    rw [panel,beq_iff_eq.mp both.2]
    ext p
    exact board_bits
  simp only [masks,family,Set.mem_ofPred_eq,free_groups ok,costAt,panel_eq,
    inter_eq_right.mpr (inside s a),inter_eq_right.mpr (inside s b),and_assoc]

theorem reverse_pixels (s : Shape) (b : ℕ) :
    pixels s (reverseBits s b) = inverted (dims s) (pixels s b) := by
  ext q
  by_cases hq : q ∈ box (dims s)
  · have small := pos_lt hq
    rw [lit hq,reverseBits,marks_iff,and_iff_right small,← voxel_pixels (Matrix.flip_lt small),
      Matrix.flip_voxel small,voxel_pos hq,in_mirror]
  · exact iff_of_false (fun a => hq (inside _ _ a)) (fun b => hq (inverted_inside (inside _ _) b))

theorem inv_distance (s : Shape) (A B : Routing.Mask Axis) :
    distance (inverted (dims s) A) B = distance A (inverted (dims s) B) := by
  have inj := (show Function.LeftInverse (mirror (dims s)) (mirror (dims s))
    from mirror_twice (dims s)).injective
  have both (P Q : Routing.Mask Axis) :
      distance (inverted (dims s) P) (inverted (dims s) Q) = distance P Q := by
    rw [distance,inverted,inverted,← image_sdiff _ _ inj,← image_sdiff _ _ inj,
      ← image_union,card_image_of_injective _ inj,distance]
  rw [← both A (inverted (dims s) B),invert_twice]

theorem inv_same (s : Shape) (A : Routing.Mask Axis) :
    Homometric A (inverted (dims s) A) := by
  intro t
  let reflect := mirror (dims s)
  refine card_bij' (fun z _ => (reflect z.2,reflect z.1)) (fun z _ => (reflect z.2,reflect z.1))
    ?_ ?_ (fun z _ => by simp [reflect,mirror_twice]) (fun z _ => by simp [reflect,mirror_twice])
  · intro z hz
    obtain ⟨h,rfl⟩ := mem_filter.mp hz
    obtain ⟨p,q⟩ := mem_product.mp h
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ q,mem_image_of_mem _ p⟩,?_⟩
    funext i
    simp only [reflect,mirror,Pi.sub_apply]
    omega
  · intro z hz
    obtain ⟨h,rfl⟩ := mem_filter.mp hz
    obtain ⟨p,q⟩ := mem_product.mp h
    refine mem_filter.mpr ⟨mem_product.mpr ⟨in_mirror.mp q,in_mirror.mp p⟩,?_⟩
    funext i
    simp only [reflect,mirror,Pi.sub_apply]
    omega

end
end Diffraction.Atlas.P25
