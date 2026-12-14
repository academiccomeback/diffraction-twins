import Diffraction.Margin.Check
import Diffraction.Returns.Twins

set_option autoImplicit false
noncomputable section
namespace Diffraction.Margin
open Returns General AddMonoidAlgebra Finset
open scoped Pointwise


/-! The list entries denote physical images from the requested class.
Modes 0 and 1 fix the source. Mode 2 admits either source, with a single
copy of the clean reading. -/
variable {r m : ℕ} {c : Candidate}

def number (c : Candidate) := full (imageOf c)
def subsetCodes (r m : ℕ) := (labels r).filter (fun c => m=2 ∨ c.1 = decide (m=1))
def data (r m : ℕ) := (subsetCodes r m).image number
def pick (m u : ℕ) : Bool := if m = 2 then u / 262144 != 0 else m == 1

theorem expand_side (r m u : ℕ) : side (expand r m u) = pick m u := by
  change ((_ + (if pick m u then 16777216 else 0)) / 16777216 != 0) = _
  cases pick m u <;> by_cases one : r = 1 <;> simp [one] <;> omega

theorem expand_slots (r m u : ℕ) :
    slot (expand r m u / 262144 % 64) = ∅ ∧
    (r = 1 → slot (expand r m u / 4096 % 64) = ∅ ∧ slot (expand r m u / 64 % 64) = ∅) := by
  have last : ∀ i, 54 ≤ i → slot i = ∅ := fun i h => if_neg (not_lt.mpr h)
  have lim : ∀ v : ℕ, v = 0 ∨ v = 16777216 →
      slot (((if r = 1 then u % 64 + 16777152 else u % 262144 + 16515072) + v) /
        262144 % 64) = ∅ := by
    intro v hv
    apply last
    split <;> omega
  constructor
  · exact lim _ (by split <;> simp <;> omega)
  intro e
  subst r
  unfold expand
  simp only [↓reduceIte]
  have aux : ∀ v : ℕ, v = 0 ∨ v = 16777216 →
      slot ((u%64+16777152+v) / 4096 % 64) = ∅ ∧ slot ((u%64+16777152+v) / 64 % 64) = ∅ := by
    intro v hv
    constructor <;> apply last <;> omega
  exact aux _ (by split <;> simp <;> omega)

theorem expand_count (hr : r=1 ∨ r=3) (m u : ℕ) : (edits (expand r m u)).card ≤ r := by
  obtain ⟨a,b⟩ := expand_slots r m u
  rw [edits,a]
  rcases hr with e|e
  · obtain ⟨c,d⟩ := b e
    rw [c,d]
    simpa [e,change] using slot_small (expand r m u % 64)
  · let w := expand r m u
    simp only [show ∀ T, change T ∅ = T from by simp [change]]
    refine (change_small _ _).trans ?_
    have h := change_small (slot (w % 64)) (slot (w / 64 % 64))
    have := slot_small (w % 64)
    have := slot_small (w / 64 % 64)
    have := slot_small (w / 4096 % 64)
    dsimp only [w] at *
    omega

theorem packed_full {S : Pattern} (hs : Legal S) :
    (ink S % (1 <<< 564)) * (ink S / (1 <<< 564)) = full S := by
  have b := forward_small hs
  simp only [ink_parts hs,Nat.shiftLeft_eq,one_mul,Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (by positivity : 0 < 2^564),
    Nat.mod_eq_of_lt b,Nat.div_eq_of_lt b,zero_add,full]

theorem in_data (hr : r=1 ∨ r=3) (m u : ℕ) : photo r m u ∈ data r m := by
  let U := expand r m (u % 524288)
  let c : Candidate := (side U,edits U)
  have h : c ∈ labels r :=
    label_iff.mpr ⟨edits_legal U,expand_count hr _ _⟩
  refine mem_image.mpr ⟨c,mem_filter.mpr ⟨h,?_⟩,?_⟩
  · dsimp only [c,U]
    rw [expand_side,pick]
    by_cases z : m = 2 <;> simp [z]
    apply Bool.eq_iff_iff.mpr; simp
  unfold photo
  dsimp only
  rw [compiled_ink]
  exact (packed_full (legal_image h)).symm

theorem alternatives_card (r : ℕ) :
    (alternatives r).card = ∑ i ∈ range (r+1), Nat.choose 54 i := by
  have e := labels_card r
  rw [labels,card_product,card_univ,Fintype.card_bool] at e
  omega

theorem side_count (r m : ℕ) (hm : m ≠ 2) :
    (data r m).card ≤ ∑ i ∈ range (r+1), Nat.choose 54 i := by
  have p : subsetCodes r m ⊆ ({decide (m=1)} : Finset Bool) ×ˢ alternatives r := by
    intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    exact mem_product.mpr ⟨mem_singleton.mpr (b.resolve_left hm),(mem_product.mp a).2⟩
  refine card_image_le.trans ((card_le_card p).trans ?_)
  rw [card_product,card_singleton,one_mul,alternatives_card]

theorem joint_count (r : ℕ) :
    (data r 2).card ≤ 2 * (∑ i ∈ range (r+1), Nat.choose 54 i) - 1 := by
  have c : ∀ b, (b,∅) ∈ labels r := by simp [label_iff,Legal]
  have equal : number (false,∅) = number (true,∅) := by
    simpa [number,imageOf,first,second] using twin_products 12 (by decide)
  have reduced : data r 2 ⊆ ((labels r).erase (true,∅)).image number := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    by_cases h : a = (true,∅)
    · exact mem_image.mpr ⟨(false,∅),mem_erase.mpr ⟨by simp,c _⟩,by rw [h,equal]⟩
    exact mem_image.mpr ⟨a,mem_erase.mpr ⟨h,(mem_filter.mp ha).1⟩,rfl⟩
  refine (card_le_card reduced).trans (card_image_le.trans ?_)
  rw [card_erase_of_mem (c true),labels_card]

end Diffraction.Margin
