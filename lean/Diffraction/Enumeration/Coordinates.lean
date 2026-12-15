import Diffraction.Enumeration.Grid
import Diffraction.Enumeration.Products

/-! Index arithmetic shared by the packed polynomial and graph checks. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Enumeration.Matrix
open Manifest Routing Grid

def tag (p : Shape) : Index Axis := index (dims p)
def coords (a : Index Axis) : Shape := ⟨a 0,a 1,a 2⟩
def stamp (s : Shape) (i : ℕ) := tag (locate s i)

variable {p q s : Shape} {u v z : Index Axis} {i j : ℕ}

@[simp] theorem tag_x (p : Shape) : tag p 0 = p.width := by simp [tag,dims]
@[simp] theorem tag_y (p : Shape) : tag p 1 = p.height := by simp [tag,dims]
@[simp] theorem tag_z (p : Shape) : tag p 2 = p.depth := by simp [tag,dims]
@[simp] theorem tag_coords (a : Index Axis) : tag (coords a) = a := by
  ext i
  rcases Grid.axes i with rfl | rfl | rfl <;> simp [coords]

@[simp] theorem coords_tag (p : Shape) : coords (tag p) = p := by simp [coords]
@[simp] theorem dims_locate (s : Shape) (i : ℕ) : dims (locate s i) = voxel s i := rfl

theorem stamp_eq (s : Shape) (i : ℕ) : stamp s i = index (voxel s i) := rfl

theorem fits_iff : fits p s = true ↔ dims p ∈ box (dims s) := by
  rw [Grid.coords]
  simp [fits,dims,and_assoc]

theorem fits_lengths : fits p (lengths u) = true ↔ tag p ≤ u := by
  simp only [fits,lengths,Bool.and_eq_true,decide_eq_true_eq,Nat.lt_succ_iff]
  constructor
  · rintro ⟨⟨a,b⟩,c⟩ i
    rcases Grid.axes i with rfl | rfl | rfl
    · rwa [tag_x]
    · rwa [tag_y]
    · rwa [tag_z]
  · intro h
    exact ⟨⟨by simpa using h 0,by simpa using h 1⟩,by simpa using h 2⟩

theorem lower_iff : lower q p = true ↔ tag q ≤ tag p := by
  rw [← fits_lengths]
  simp [fits,lower,lengths]

@[simp] theorem tag_sub (p q : Shape) : tag (sub p q) = tag p - tag q := by
  ext i
  rcases Grid.axes i with rfl | rfl | rfl <;> simp [sub]

theorem place_eq (s p : Shape) : place s p = pos s (dims p) := by simp [pos,place,dims]

theorem place_lt (h : fits p s = true) : place s p < s.volume := by
  rw [place_eq]
  exact pos_lt (fits_iff.mp h)

theorem locate_fits (h : i < s.volume) : fits (locate s i) s = true :=
  fits_iff.mpr (voxel_mem h)

@[simp] theorem place_locate (s : Shape) (i : ℕ) : place s (locate s i) = i := by
  rw [place_eq,dims_locate,pos_voxel]

@[simp] theorem locate_place (h : fits p s = true) : locate s (place s p) = p := by
  have eq : dims (locate s (place s p)) = dims p := by
    rw [place_eq,dims_locate,voxel_pos (fits_iff.mp h)]
  simpa only [shape_dims] using congrArg shape eq

theorem stamp_bound (hi : i < (lengths u).volume) : stamp (lengths u) i ≤ u :=
  fits_lengths.mp (locate_fits hi)

theorem stamp_inj (h : stamp s i = stamp s j) : i = j := by
  simpa [stamp] using congrArg (fun a => place s (coords a)) h

@[simp] theorem stamp_place (h : fits p s = true) : stamp s (place s p) = tag p := by
  rw [stamp,locate_place h]

theorem flip_lt (hi : i < s.volume) : flip s i < s.volume := by unfold flip; omega

theorem stamp_flip (hi : i < (lengths u).volume) :
    stamp (lengths u) (flip (lengths u) i) = u - stamp (lengths u) i := by
  let a := stamp (lengths u) i
  have bound : a ≤ u := stamp_bound hi
  have fitsOther : fits (coords (u-a)) (lengths u) = true := by
    rw [fits_lengths,tag_coords]
    exact sub_bound _ _
  have e : place (lengths u) (coords (u-a)) + place (lengths u) (coords a) + 1 =
      (lengths u).volume := by
    let w := u 0 + 1
    let h := u 1 + 1
    change ((u-a) 0 + w*((u-a) 1+h*(u-a) 2)) + (a 0 + w*(a 1+h*a 2)) + 1 =
      w*h*(u 2+1)
    rw [add_add_add_comm,← left_distrib,add_add_add_comm,← left_distrib,
      ← Finsupp.add_apply,← Finsupp.add_apply,← Finsupp.add_apply,tsub_add_cancel_of_le bound]
    dsimp [w,h]
    ring
  have back : place (lengths u) (coords a) = i := by simp [a,stamp]
  have idx : flip (lengths u) i = place (lengths u) (coords (u-a)) := by
    unfold flip
    omega
  rw [idx,stamp_place fitsOther,tag_coords]

theorem other_lengths (e : u + v = cap (dims s)) (pos : ∀ j, 0 < dims s j) :
    other s (lengths v) = lengths u := by
  have all (j : Axis) : u j + v j + 1 = (dims s j).toNat := by
    have := DFunLike.congr_fun e j
    rw [Finsupp.add_apply,cap_apply] at this
    have := pos j
    omega
  have x := all 0
  have y := all 1
  have z := all 2
  simp only [other,lengths,Shape.mk.injEq,dims,xyz_x,xyz_y,xyz_z,Int.toNat_natCast] at *
  omega

end Diffraction.Enumeration.Matrix
