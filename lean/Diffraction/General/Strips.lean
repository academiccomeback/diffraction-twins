import Diffraction.General.Layout

set_option autoImplicit false
noncomputable section
namespace Diffraction.General
open AddMonoidAlgebra Finset
open scoped Pointwise


variable {n : ℕ}

theorem strip_bounds (b : Bool) (d : Word n) {x y : ℤ}
    (h : atXY (strip b d) x y ≠ 0) :
    0 ≤ x ∧ x < 12*(n:ℤ) ∧ -3 ≤ y ∧ y < 6 := by
  rw [strip_as_tiles,atXY_sum] at h
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero h
  have := tile_bounds _ _ _ hi
  omega

theorem index_div {x : ℤ} (hx : 0 ≤ x) (h : x < 12*(n:ℤ)) :
    ∃ i : Fin n, 12*(i.val:ℤ) ≤ x ∧ x < 12*(i.val:ℤ)+12 := by
  refine ⟨⟨(x/12).toNat, by omega⟩, ?_⟩
  simp only
  omega

theorem seed_bit (b : Bool) : Binary (seed b) := by
  intro x y
  rw [seed_at]; split <;> simp

theorem seed_col (b : Bool) (x : ℤ) : weight ((seed b).coeff x) ≤ 3 := by
  have sub : ((seed b).coeff x).coeff.support ⊆ ({0,1,2}: Finset ℤ) := by
    intro i hi
    have h := seed_box b x i (Finsupp.mem_support_iff.mp hi)
    simp only [mem_insert, mem_singleton]
    omega
  rw [weight_extend _ sub]
  have aux (y : ℤ) : ((seed b).coeff x |>.coeff y).natAbs ≤ 1 := by
    change (atXY (seed b) x y).natAbs ≤ 1
    rcases seed_bit b x y with h|h <;> simp [h]
  calc
    _ ≤ ∑ _i ∈ ({0,1,2}:Finset ℤ), 1 := sum_le_sum fun i _ => aux i
    _ = _ := by decide

theorem tile_col (b : Bool) (d : Word n) (i : Fin n) (x : ℤ) :
    weight ((tile b d i).coeff x) ≤ 6 := by
  have h := seed_col b (-(12*(i.val:ℤ))+x)
  cases E : switchBit b d i
  · simpa [tile,E,dot,show (single 0 1:Y) = 1 by rfl] using
      (show weight ((seed b).coeff (-(12*(i.val:ℤ))+x)) ≤ 6 by omega)
  · simp only [tile,E,↓reduceIte,coeff_add,Finsupp.add_apply]
    refine (weight_add _ _).trans ?_
    simp only [dot,coeff_single_mul_apply]
    rw [mul_comm (single 0 (1:ℤ)),mul_comm (single (offset b) (1:ℤ))]
    simp only [weight_shift,Int.natAbs_one,mul_one]
    omega

theorem strip_col (b : Bool) (d : Word n) (x : ℤ) :
    weight ((strip b d).coeff x) ≤ 6 := by
  by_cases h : 0 ≤ x ∧ x < 12*(n:ℤ)
  · obtain ⟨i,lo,hi⟩ := index_div h.1 h.2
    have e : (strip b d).coeff x = (tile b d i).coeff x :=
      AddMonoidAlgebra.ext (Finsupp.ext fun _ => strip_at b d i lo hi)
    rw [e]; exact tile_col _ _ _ _
  · have z : (strip b d).coeff x = 0 := by
      apply AddMonoidAlgebra.ext
      apply Finsupp.ext
      intro y
      change atXY (strip b d) x y = 0
      by_contra bad
      have := strip_bounds _ _ bad
      omega
    simp [z]

theorem strip_binary (b : Bool) (d : Word n) : Binary (strip b d) := by
  intro x y
  by_cases h : atXY (strip b d) x y = 0
  · exact Or.inl h
  have a := strip_bounds _ _ h
  obtain ⟨i,lo,hi⟩ := index_div a.1 a.2.1
  rw [strip_at _ _ _ lo hi, tile_at]
  let j := x - 12*(i.val:ℤ)
  change _ + (if _ then _ else _) = _ ∨ _
  cases sw : switchBit b d i
  · simpa using seed_bit b j y
  simp only [↓reduceIte]
  rcases seed_bit b j y with e|e
  · rw [show atXY (seed b) (x-12*(i.val:ℤ)) y = 0 from e, zero_add]
    exact seed_bit b _ _
  · have g : atXY (seed b) j (y-offset b) = 0 := by
      by_contra bad
      have fa := seed_box b _ _ bad
      have fb := seed_box b j y (by simp [e])
      unfold offset at fa; split at fa <;> omega
    exact .inr (by change atXY (seed b) j y + atXY (seed b) j (y-offset b) = 1; rw [g,e,add_zero])

theorem intact_strip (d : Word n) {x : ℤ} (hx : 0 ≤ x) (hw : x < 12*(n:ℤ)) :
    atXY (strip false d) x 1 = 1 := by
  obtain ⟨i,lo,hi⟩ := index_div hx hw
  rw [strip_at _ _ _ lo hi, tile_at, seed_row (by omega) (by omega)]
  have z : atXY (seed false) (x-12*(i.val:ℤ)) (1-offset false) = 0 := by
    by_contra h
    have := seed_box _ _ _ h
    simp [offset] at this
  simp [z]

theorem empty_strip (d : Word n) (i : Fin n) (y : ℤ) :
    atXY (strip true d) (12*(i.val:ℤ)+5) y = 0 := by
  rw [strip_at _ _ i (by omega) (by omega), tile_at]
  rw [show 12*(i.val:ℤ)+5-12*(i.val:ℤ)=5 by omega]
  simp [seed_gap]

theorem ends_strip (d : Word n) (hd : Ends d false) (hn : 0 < n)
    {x : ℤ} (h : x = 0 ∨ x = 12*(n:ℤ)-1) (y : ℤ) :
    atXY (strip false d) x y = atXY (strip true d) x y := by
  obtain ⟨i,lo,hi⟩ := index_div (n:=n) (x:=x) (by omega) (by omega)
  have a : d i = false := hd i (by omega)
  have c : d i.rev = false := hd _ (by simp only [Fin.val_rev]; omega)
  rw [strip_at _ _ _ lo hi,strip_at _ _ _ lo hi,tile_at,tile_at]
  simp only [switchBit,Bool.false_eq_true,↓reduceIte,a,c,add_zero]
  exact seed_ends (by omega) _

end Diffraction.General
