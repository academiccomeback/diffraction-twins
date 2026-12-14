import Diffraction.General.Strips

set_option autoImplicit false
noncomputable section
namespace Diffraction.General
open AddMonoidAlgebra Finset
open scoped Pointwise


variable {n : ℕ}

def band (b : Bool) (d s : Word n) (j : Fin n) : XY :=
  if s j then dot 0 (9*(j.val:ℤ)+3) 1 * strip b d else 0

theorem mask_bands (b : Bool) (d s : Word n) :
    mask b d s = ∑ j, band b d s j := by
  rw [mask, vert, map_sum, Finset.sum_mul]
  refine sum_congr rfl fun j _ => ?_
  cases h : s j <;> simp [band, h, dot]

theorem at_band (b : Bool) (d s : Word n) (j : Fin n) (x y : ℤ) :
    atXY (band b d s j) x y =
    if s j then atXY (strip b d) x (y-(9*(j.val:ℤ)+3)) else 0 := by
  unfold band
  cases s j <;> simp [translate_at]

theorem band_bounds (b : Bool) (d s : Word n) (j : Fin n) {x y : ℤ}
    (h : atXY (band b d s j) x y ≠ 0) :
    0 ≤ x ∧ x < 12*(n:ℤ) ∧ 9*(j.val:ℤ) ≤ y ∧ y < 9*(j.val:ℤ)+9 := by
  rw [at_band] at h
  split at h
  · have := strip_bounds _ _ h; omega
  · contradiction

theorem mask_box (b : Bool) (d s : Word n) :
    InBox (12*n) (9*n) (mask b d s) := by
  intro x y h
  rw [mask_bands, atXY_sum] at h
  obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero h
  have := band_bounds _ _ _ _ hj
  omega

theorem mask_at_band (b : Bool) (d s : Word n) (j : Fin n) {x y : ℤ}
    (lo : 9*(j.val:ℤ) ≤ y) (hi : y < 9*(j.val:ℤ)+9) :
    atXY (mask b d s) x y = atXY (band b d s j) x y := by
  rw [mask_bands, atXY_sum]
  refine sum_eq_single j ?_ (by simp)
  intro k _ h
  by_contra ne
  have := band_bounds _ _ _ _ ne
  apply h; exact Fin.ext (by omega)

theorem mask_binary (b : Bool) (d s : Word n) : Binary (mask b d s) := by
  intro x y
  by_cases h : atXY (mask b d s) x y = 0
  · exact Or.inl h
  have a := mask_box _ _ _ x y h
  let j : Fin n := ⟨(y/9).toNat, by omega⟩
  have lo : 9*(j.val:ℤ) ≤ y := by unfold j; simp only; omega
  have hi : y < 9*(j.val:ℤ)+9 := by unfold j; simp only; omega
  rw [mask_at_band _ _ _ _ lo hi,at_band]
  cases s j
  · simp
  · simp only [↓reduceIte]; exact strip_binary b d _ _

theorem mask_row (d s : Word n) (j : Fin n) (hj : s j = true)
    {x : ℤ} (hx : 0 ≤ x) (hw : x < 12*(n:ℤ)) :
    atXY (mask false d s) x (9*(j.val:ℤ)+4) = 1 := by
  rw [mask_at_band _ _ _ j (by omega) (by omega),at_band,if_pos hj]
  rw [show 9*(j.val:ℤ)+4-(9*(j.val:ℤ)+3)=1 by omega]
  exact intact_strip _ hx hw

theorem mask_hole (d s : Word n) (i : Fin n) (y : ℤ) :
    atXY (mask true d s) (12*(i.val:ℤ)+5) y = 0 := by
  rw [mask_bands, atXY_sum]
  refine sum_eq_zero fun j _ => ?_
  simp [at_band, empty_strip]

theorem mask_identical_contacts (d s : Word n) (hd : Ends d false) (hn : 0 < n)
    {x : ℤ} (h : x = 0 ∨ x = 12*(n:ℤ)-1) (y : ℤ) :
    atXY (mask false d s) x y = atXY (mask true d s) x y := by
  rw [mask_bands,mask_bands,atXY_sum,atXY_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [at_band,at_band,ends_strip d hd hn h]

def selected (s : Word n) := univ.filter (fun j => s j = true)

theorem selected_many {k : ℕ} (hk : 0 < k) {s : Word n} (hs : VGood k s) :
    4*k < (selected s).card := by
  have mass1 : weight 1 = 1 := weight_single 0 1
  have cert := hs 1 0 (.inl one_ne_zero) (by rw [mass1,weight_zero];omega)
    (by
      intro j hj
      have h : j = 0 := by simpa [AddMonoidAlgebra.one_def] using hj
      omega) (by simp)
  rw [mul_one,mul_zero,add_zero,vertR] at cert
  refine lt_of_lt_of_le cert ((weight_sum _ _).trans ?_)
  have e : (selected s).card = ∑ j, if s j then (1:ℕ) else 0 := by
    simp [selected]
  rw [e]
  refine sum_le_sum fun j _ => ?_
  cases s j <;> simp

end Diffraction.General
