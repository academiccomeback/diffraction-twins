import Diffraction.Sparse.Count
import Diffraction.Sparse.Product
import Diffraction.Optics.Toggles
import Diffraction.Atlas.Exceptional

set_option autoImplicit false
noncomputable section
namespace Diffraction.Sparse
open Atlas Optics
open Finset Routing

open Enumeration Enumeration.Manifest Enumeration.Grid


/-! A label is a side and the complete post-edit mask. On a fixed
side there is a unique toggle set giving each such mask. -/

abbrev Label := Bool × ℕ

def source (x : Entry) (f : Bool) := pixels x.s (fromSide x f)

def lane (x : Entry) (f : Bool) :=
  (perSide x.s (source x f) 3).image fun p => (f,encode x.s p)

def labels (x : Entry) := (univ : Finset Bool).biUnion (lane x)

def reading (x : Entry) (p : Label) := projection x.s.volume p.2

variable {x : Entry} {f g : Bool} {a b n i : ℕ} {P : Routing.Mask Axis}

theorem source_inside (x : Entry) (f : Bool) : source x f ⊆ box (dims x.s) := inside _ _

theorem lane_iff : (g,b) ∈ lane x f ↔
    f = g ∧ b < 2^x.s.volume ∧ wt x.s.volume (fromSide x f) b ≤ 3 := by
  rw [lane,mem_image]
  constructor
  · rintro ⟨P,m,e⟩
    obtain ⟨u,v⟩ := (perSide_spec (source_inside x f)).mp m
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    rw [← pixels_encode u,source,distance_eq] at v
    exact ⟨rfl,encode_lt u,v⟩
  rintro ⟨rfl,small,cost⟩
  refine ⟨pixels x.s b,(perSide_spec (source_inside x f)).mpr ⟨inside _ _,?_⟩,?_⟩
  · rw [source,distance_eq];exact cost
  rw [encode_pixels small]

theorem labels_iff : (f,b) ∈ labels x ↔
    b < 2^x.s.volume ∧ wt x.s.volume (fromSide x f) b ≤ 3 := by
  simp only [labels,mem_biUnion,mem_univ,true_and,lane_iff,exists_eq_left]

theorem labels_post (f : Bool) (u : P ⊆ box (dims x.s))
    (v : distance (source x f) P ≤ 3) : (f,encode x.s P) ∈ labels x := by
  rw [labels_iff]
  have h : distance (source x f) (pixels x.s (encode x.s P)) ≤ 3 := by
    rwa [pixels_encode u]
  rw [source,distance_eq] at h
  exact ⟨encode_lt u,h⟩

theorem lane_count (x : Entry) (f : Bool) :
    (lane x f).card = ∑ j ∈ range 4, x.s.volume.choose j := by
  rw [lane,card_image_iff.mpr,perSide_count]
  intro P hP Q hQ eq
  have p := ((perSide_spec (source_inside x f)).mp hP).1
  have q := ((perSide_spec (source_inside x f)).mp hQ).1
  have e : encode x.s P = encode x.s Q := (Prod.mk.inj eq).2
  simpa only [pixels_encode p,pixels_encode q] using congrArg (pixels x.s) e

theorem labels_card (x : Entry) :
    (labels x).card = 2 * ∑ j ∈ range 4, x.s.volume.choose j := by
  rw [labels,card_biUnion]
  · simp [lane_count]
  intro f _ g _ h
  refine disjoint_left.mpr ?_
  rintro ⟨b,n⟩ u v
  exact h ((lane_iff.mp u).1.trans (lane_iff.mp v).1.symm)

theorem flip_price (n a b i : ℕ) :
    wt n a (toggle n b i) ≤ wt n a b + 1 := by
  unfold toggle
  split
  · have t : changes n a (b ^^^ bit i) ⊆ insert i (changes n a b) := by
      intro j hj
      by_cases e : i = j
      · exact mem_insert.mpr (.inl e.symm)
      apply mem_insert_of_mem
      rw [chosen,Nat.testBit_xor,Bool.eq_false_iff.mpr
        (show (bit i).testBit j ≠ true from fun z => e ((test_bit _ _).mp z)),Bool.xor_false] at hj
      exact chosen.mpr hj
    rw [← amount,← amount]
    exact (card_le_card t).trans (card_insert_le _ _)
  omega

theorem flip_small (h : a < 2^n) (i : ℕ) : toggle n a i < 2^n := by
  unfold toggle
  split
  · exact Nat.xor_lt_two_pow h (Optics.bit_small (by assumption))
  exact h

theorem side_small (h : x ∈ entries) (f : Bool) : fromSide x f < 2^x.s.volume := by
  have t := all_verified h
  cases f
  · have e := encode_lt t.robust.insideA
    rw [t.codeA] at e
    exact e
  have e := encode_lt t.robust.insideB
  rw [t.codeB] at e
  exact e

theorem post_member (h : x ∈ entries) (u : ℕ) : (selector u,post x u) ∈ labels x := by
  rw [labels_iff,post,edit]
  refine ⟨flip_small (flip_small (flip_small (side_small h _) _) _) _,?_⟩
  refine (flip_price _ _ _ _).trans (Nat.succ_le_succ ?_)
  refine (flip_price _ _ _ _).trans (Nat.succ_le_succ ?_)
  refine (flip_price _ _ _ _).trans (Nat.succ_le_succ ?_)
  simp [wt_sum]

theorem mirrored_eq (n a i : ℕ) : rev n (toggle n a i) = mirrored n (rev n a) i := by
  unfold toggle mirrored
  split
  · exact rev_xor (by assumption) _
  rfl

theorem code_read (x : Entry) (u : ℕ) :
    reading x (selector u,post x u) = code x u := by
  simp only [reading,projection,code,post,edit,mirrored_eq]
  cases selector u <;> rfl

end Diffraction.Sparse
