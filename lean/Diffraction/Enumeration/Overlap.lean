import Diffraction.Enumeration.Lag
import Diffraction.Enumeration.ScreenProof

/-! Cross-correlations between specified parallel sections. Restricting
both factors to a common flat coordinate preserves all cross-lags between
the corresponding sections, even when the sections differ. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Enumeration.Matrix
open Manifest Routing Grid MvPolynomial Finset

variable {s c p q : Shape} {A B : Routing.Mask Axis} {x y z : Point Axis}
  {u v : Index Axis} {U V : Poly Axis ℤ}

def clips (c : Shape) : Finset Axis := univ.filter (fun i => side c i = 1)

@[simp] theorem clips_iff {i : Axis} : i ∈ clips c ↔ side c i = 1 := by simp [clips]

theorem clips_flat (v : Index Axis) : Flat (clips (lengths v)) v := by
  intro i hi
  rcases Grid.axes i with rfl | rfl | rfl <;> simpa [side,lengths] using hi

theorem no_clips (v : Index Axis) : Flat (clips ⟨0,0,0⟩) v := by
  intro i hi
  rcases Grid.axes i with rfl | rfl | rfl <;> simp [side] at hi

structure WindowOK (s c p q : Shape) : Prop where
  first : dims p ∈ box (dims s)
  last : dims q ∈ box (dims s)
  start : ∀ i, i ∈ clips c ∨ dims p i = 0 ∨ dims q i = 0

theorem window_ok {i j : ℕ} (hi : i < s.volume) (hj : j < s.volume)
    (h : origin c (locate s i) (locate s j) = true) :
    WindowOK s c (locate s i) (locate s j) := by
  refine ⟨voxel_mem hi,voxel_mem hj,?_⟩
  intro k
  simp only [origin,aligned,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,or_assoc] at h
  rcases Grid.axes k with rfl | rfl | rfl
  · simpa [side,dims] using h.1.1
  · simpa [side,dims] using h.1.2
  · simpa [side,dims] using h.2

theorem side_cast (s : Shape) (i : Axis) : (side s i : ℤ) = dims s i := by
  rcases Grid.axes i with rfl | rfl | rfl <;> rfl

theorem span_side (s c p q : Shape) (i : Axis) :
    side (spanBox s c p q) i = countDim (side s i) (side c i) (side p i) (side q i) := by
  rcases Grid.axes i with rfl | rfl | rfl <;> rfl

theorem WindowOK.dim (w : WindowOK s c p q) (i : Axis) :
    dims (spanBox s c p q) i =
      if i ∈ clips c then 1 else dims s i - max (dims p i) (dims q i) := by
  have hp := mem_box.mp w.first i
  have hq := mem_box.mp w.last i
  rw [← side_cast,span_side,countDim]
  simp only [clips_iff,beq_iff_eq]
  split
  · simp
  · rw [Int.natCast_sub,Nat.cast_max,side_cast,side_cast,side_cast]
    rw [← Int.ofNat_le,Nat.cast_max,side_cast,side_cast,side_cast]
    omega

theorem WindowOK.shift (w : WindowOK s c p q)
    (hz : z ∈ box (dims (spanBox s c p q))) :
    (dims p + z ∈ box (dims s) ∧ On (clips c) (tag p) (index (dims p + z))) ∧
    (dims q + z ∈ box (dims s) ∧ On (clips c) (tag q) (index (dims q + z))) := by
  have bounds (i : Axis) := mem_box.mp hz i
  simp only [w.dim] at bounds
  have zero (i : Axis) (hi : i ∈ clips c) : z i = 0 := by
    have := bounds i
    rw [if_pos hi] at this
    omega
  have hp := mem_box.mp w.first
  have hq := mem_box.mp w.last
  constructor <;> constructor
  · apply mem_box.mpr
    intro i
    rw [Pi.add_apply]
    have := bounds i
    have := hp i
    split at * <;> omega
  · intro i hi
    simp only [tag,index_apply,Pi.add_apply,zero i hi,add_zero]
  · apply mem_box.mpr
    intro i
    rw [Pi.add_apply]
    have := bounds i
    have := hq i
    split at * <;> omega
  · intro i hi
    simp only [tag,index_apply,Pi.add_apply,zero i hi,add_zero]

theorem WindowOK.offset (w : WindowOK s c p q)
    (hx : x ∈ box (dims s)) (hy : y ∈ box (dims s))
    (fixed : On (clips c) (tag p) (index x))
    (eq : dims p - dims q = x-y) :
    x - dims p ∈ box (dims (spanBox s c p q)) := by
  apply mem_box.mpr
  intro i
  rw [w.dim,Pi.sub_apply]
  have hl := mem_box.mp hx i
  have hr := mem_box.mp hy i
  have hp := mem_box.mp w.first i
  have rel := congrFun eq i
  rw [Pi.sub_apply,Pi.sub_apply] at rel
  split
  · next h =>
    have e := fixed i h
    rw [tag,index_apply,index_apply] at e
    omega
  · have := w.start i
    rcases this with h | h | h <;> first | contradiction | omega

def hits (s c p q : Shape) (A : Routing.Mask Axis) : ℕ :=
  ((box (dims (spanBox s c p q))).filter
    fun z => dims p + z ∈ A ∧ dims q + z ∈ A).card

def sectionAt (c p : Shape) (A : Routing.Mask Axis) : Routing.Mask Axis :=
  A.filter (fun x => On (clips c) (tag p) (index x))

def crossCount (A B : Routing.Mask Axis) (d : Point Axis) : ℕ :=
  ((A ×ˢ B).filter fun t => d = t.1-t.2).card

theorem WindowOK.hits_eq (w : WindowOK s c p q) (ha : A ⊆ box (dims s)) :
    hits s c p q A = crossCount (sectionAt c p A) (sectionAt c q A) (dims p - dims q) := by
  unfold hits crossCount
  refine card_bij' (fun z _ => (dims p+z,dims q+z)) (fun t _ => t.1-dims p) ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨mem,hp,hq⟩ := mem_filter.mp hz
    have aux := w.shift mem
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨hp,aux.1.2⟩,
      mem_filter.mpr ⟨hq,aux.2.2⟩⟩,by simp⟩
  · rintro ⟨x,y⟩ h
    obtain ⟨mem,eq⟩ := mem_filter.mp h
    obtain ⟨hp,hq⟩ := mem_product.mp mem
    obtain ⟨xa,fixed⟩ := mem_filter.mp hp
    obtain ⟨ya,-⟩ := mem_filter.mp hq
    change dims p - dims q = x-y at eq
    refine mem_filter.mpr ⟨w.offset (ha xa) (ha ya) fixed eq,?_⟩
    change dims p + (x-dims p) ∈ A ∧ dims q + (x-dims p) ∈ A
    have e : dims q + (x - dims p) = y := by
      funext i
      have := congrFun eq i
      simp only [Pi.add_apply,Pi.sub_apply] at *
      omega
    rwa [add_sub_cancel,e,and_iff_right xa]
  · intro z _
    simp
  · rintro ⟨x,y⟩ h
    have eq : dims p - dims q = x-y := (mem_filter.mp h).2
    apply Prod.ext
    · simp
    · funext i
      have := congrFun eq i
      simp only [Pi.add_apply,Pi.sub_apply] at *
      omega

end Diffraction.Enumeration.Matrix
