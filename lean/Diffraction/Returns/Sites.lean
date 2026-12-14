import Diffraction.Returns.Labels

set_option autoImplicit false
noncomputable section
namespace Diffraction.Returns
open General AddMonoidAlgebra Finset
open scoped Pointwise


/-! Coordinate bridge. The search numbers a site x + 6y. These are
ordinary sets of physical toggles in a 6 by 9 rectangle. -/
variable {S E : Pattern}

def xy (i : ℕ) : ℕ × ℕ := (i%6,i/6)
def cells (S : Pattern) : Changes := S.image xy

theorem xy_inj : Function.Injective xy := by
  intro i j e
  simp [xy] at e
  omega

theorem cells_size (S : Pattern) : (cells S).card = S.card :=
  card_image_of_injective _ xy_inj

theorem cells_inside (hs : Legal S) : inside 6 9 (cells S) := by
  intro a h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  have := hs _ hi
  dsimp [xy]
  omega

theorem cell_iff (S : Pattern) (x y : ℕ) :
    (x,y) ∈ cells S ↔ x < 6 ∧ x + 6*y ∈ S := by
  rw [cells,mem_image]
  simp only [xy,Prod.mk.injEq]
  constructor
  · rintro ⟨i,hi,e,f⟩
    exact ⟨by omega,by rwa [show x + 6*y = i by omega]⟩
  rintro ⟨h,i⟩
  exact ⟨_,i,by omega,by omega⟩

theorem sheet_at (S : Pattern) (x y : ℕ) :
    atXY (sheet S) x y = if x < 6 ∧ x+6*y ∈ S then 1 else 0 := by
  rw [sheet,atXY_sum]
  simp only [dot_at,Nat.cast_inj]
  by_cases h : x < 6
  · have hx (i : ℕ) : (i%6=x ∧ i/6=y) ↔ i = x+6*y := by omega
    simp [hx,h]
  · simp [h,show ∀ i : ℕ, i%6 ≠ x from fun _ => by omega]

theorem sheet_support (hs : Legal S) : InBox 6 9 (sheet S) := by
  intro x y h
  rw [sheet,atXY_sum] at h
  obtain ⟨i,hi,v⟩ := exists_ne_zero_of_sum_ne_zero h
  have := hs i hi
  rw [dot_at] at v
  split at v
  · omega
  contradiction

theorem sheet_bits (hs : Legal S) : Binary (sheet S) := by
  intro x y
  by_cases h : atXY (sheet S) x y = 0
  · exact .inl h
  obtain ⟨a,_,b,_⟩ := sheet_support hs x y h
  lift x to ℕ using a
  lift y to ℕ using b
  rw [sheet_at]
  split <;> simp

theorem paint_legal (b : Bool) (he : Legal E) : Legal (paint b E) :=
  (initial_legal b).change_ok he

theorem toggles (b : Bool) (he : Legal E) :
    object (b,E) = editedMask (sheet (initial b)) (cells E) := by
  apply plane_ext
  intro x y
  by_cases h : 0 ≤ x ∧ 0 ≤ y
  · lift x to ℕ using h.1
    lift y to ℕ using h.2
    change atXY (sheet (paint b E)) x y = _
    rw [edited_coefficient (sheet_bits (initial_legal b)),sheet_at,sheet_at]
    simp only [cell_iff,paint,change_mem]
    by_cases hx : x < 6 <;> by_cases ho : x+6*y ∈ initial b <;>
      by_cases eu : x+6*y ∈ E <;> simp [hx,ho,eu]
  · have zero (q : XY) (hq : InBox 6 9 q) : atXY q x y = 0 := by
      by_contra bad
      have := hq _ _ bad
      omega
    change atXY (sheet (paint b E)) x y = _
    rw [zero _ (sheet_support (paint_legal b he)),
      zero _ (edited_box (sheet_support (initial_legal b)) (cells_inside he))]

theorem occupied_sheet (S : Pattern) (x y : ℕ) :
    occupied (sheet S) x y ↔ x < 6 ∧ x+6*y ∈ S := by
  simp [occupied,sheet_at]

theorem covered_label {b : Bool} {C : Changes} {k : ℕ} (h : C ∈ possible 6 9 k) :
    ∃ E, (b,E) ∈ labels k ∧ cells E = C := by
  obtain ⟨ok,sz⟩ := possible_iff.mp h
  let E := C.image (fun p => p.1+6*p.2)
  have hE : Legal E := by
    intro i hi
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    have := ok a ha
    omega
  refine ⟨E,label_iff.mpr ⟨hE,card_image_le.trans sz⟩,?_⟩
  ext ⟨x,y⟩
  rw [cell_iff]
  constructor
  · rintro ⟨hx,e⟩
    obtain ⟨⟨u,v⟩,m,g⟩ := mem_image.mp e
    have := ok (u,v) m
    dsimp at g this
    rwa [show x=u by omega,show y=v by omega]
  intro e
  exact ⟨(ok _ e).1,mem_image.mpr ⟨(x,y),e,rfl⟩⟩

end Diffraction.Returns
