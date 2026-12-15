import Diffraction.Enumeration.Screen
import Diffraction.Enumeration.ProductsProof

/-! Electrical pruning on partially known masks. A seam must have two
distinct usable horizontal edges. Every straight repair must cost at
least two sites. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Enumeration.Matrix
open Manifest Routing Grid Finset Function

variable {s : Shape} {A B : Routing.Mask Axis} {p q : Point Axis}
  {a b : Image} {r base x t : ℕ}

theorem countAt_range (r n : ℕ) (g : ℕ → ℕ) :
    countAt r ((List.range n).map g) =
      ((range n).filter fun i => (g i).testBit r = true).card := by
  rw [countAt,List.map_map,← List.sum_toFinset _ List.nodup_range,List.toFinset_range,card_filter]
  apply sum_congr rfl
  intro j _
  simp only [Function.comp_apply]
  cases (g j).testBit r <;> rfl

theorem twice_pass {n : ℕ} {g : ℕ → ℕ} (h : ∃ i < n, (g i).testBit r = true ∧
    ∃ j < n, (g j).testBit r = true ∧ i ≠ j) :
    (seenTwice 0 ((List.range n).map g)).testBit r = true := by
  obtain ⟨i,hi,fi,j,hj,fj,diff⟩ := h
  rw [seenTwice_bit,countAt_range,Nat.zero_testBit,Bool.toNat_false,zero_add]
  exact one_lt_card.mpr ⟨_,mem_filter.mpr ⟨mem_range.mpr hi,fi⟩,
    _,mem_filter.mpr ⟨mem_range.mpr hj,fj⟩,diff⟩

theorem Shows.present (h : Shows s r a A) (active : base.testBit r = true)
    (ha : A ⊆ box (dims s)) (hp : p ∈ A) : (readOr a (pos s p) base).testBit r = true := by
  rw [readOr]
  cases e : peek a (pos s p) with
  | none => exact active
  | some c => exact (h (pos_lt (ha hp)) e).mpr (by rwa [voxel_pos (ha hp)])

theorem Shows.absent (h : Shows s r b B) (hp : p ∈ box (dims s)) (empty : p ∉ B) :
    (readOr b (pos s p) 0).testBit r = false := by
  rw [readOr]
  cases e : peek b (pos s p) with
  | none => exact Nat.zero_testBit _
  | some c =>
    apply Bool.eq_false_iff.mpr
    intro yes
    exact empty (by simpa [voxel_pos hp] using (h (pos_lt hp) e).mp yes)

def rowId (s : Shape) (p : Point Axis) := (p 1).toNat + s.height*(p 2).toNat

theorem rowId_lt (hp : p ∈ box (dims s)) : rowId s p < s.height*s.depth := by
  have h := Grid.coords.mp hp
  have t := Nat.mul_le_mul_left s.height (show (p 2).toNat+1 ≤ s.depth by omega)
  rw [Nat.mul_succ] at t
  unfold rowId
  omega

theorem seam_pass (h : Robust 0 (dims s) A B) (ha : Shows s r a A)
    (active : base.testBit r = true) (hx : x < s.width-1) :
    (seam s a base x).testBit r = true := by
  let F := (bonds 0 A).filter (fun p => p 0 = (x:ℤ))
  have high : (x:ℤ)+1 < dims s 0 := by simp [dims]; omega
  have many : 1 < F.card := h.wireBound.trans (seam_bound (Int.natCast_nonneg x) high A)
  have mark {p : Point Axis} (hp : p ∈ F) :
      rowId s p < s.height*s.depth ∧ pos s p = x + s.width * rowId s p ∧
      (readOr a (x+s.width * rowId s p) base &&&
        readOr a (x+s.width * rowId s p+1) base).testBit r = true := by
    obtain ⟨old,e⟩ := mem_filter.mp hp
    obtain ⟨left,right⟩ := mem_filter.mp old
    have p₁ : pos s p = x + s.width * rowId s p := by simp [pos,rowId,e]
    have p₂ : pos s (p+unitStep 0) = x + s.width * rowId s p + 1 := by
      simp [pos,rowId,unitStep,e]
      omega
    refine ⟨rowId_lt (h.insideA left),p₁,?_⟩
    rw [Nat.testBit_and,← p₂,← p₁,ha.present active h.insideA left,
      ha.present active h.insideA right]
    rfl
  obtain ⟨p,hp,q,hq,ne⟩ := one_lt_card.mp many
  obtain ⟨lo,ep,first⟩ := mark hp
  obtain ⟨hi,eq,last⟩ := mark hq
  apply twice_pass
  refine ⟨_,lo,first,_,hi,last,?_⟩
  intro e
  apply ne
  apply pos_inj (h.insideA (mem_filter.mp (mem_filter.mp hp).1).1)
    (h.insideA (mem_filter.mp (mem_filter.mp hq).1).1)
  rw [ep,eq,e]

theorem seams_pass (h : Robust 0 (dims s) A B) (ha : Shows s r a A)
    (active : base.testBit r = true) : (seams s a base).testBit r = true := by
  rw [seams,interBits_bit]
  refine ⟨active,?_⟩
  intro w hw
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
  exact seam_pass h ha active (List.mem_range.mp hx)

theorem holes_pass (h : Robust 0 (dims s) A B) (hb : Shows s r b B)
    (active : base.testBit r = true) (ht : t < s.height*s.depth) :
    (holes s b base t).testBit r = true := by
  let p := xyz 0 (t % s.height : ℕ) (t / s.height : ℕ)
  have positive : 0 < s.height := by simpa [dims] using h.positive 1
  have hp : p ∈ rows 0 (dims s) := by
    apply mem_box.mpr
    intro j
    rcases Grid.axes j with rfl | rfl | rfl
    · simp [p]
    · rw [update_of_ne (by decide : (1:Axis) ≠ 0)]
      exact ⟨Int.natCast_nonneg _,Int.ofNat_lt.mpr (Nat.mod_lt _ positive)⟩
    · rw [update_of_ne (by decide : (2:Axis) ≠ 0)]
      exact ⟨Int.natCast_nonneg _,Int.ofNat_lt.mpr (Nat.div_lt_of_lt_mul ht)⟩
  let F := row 0 (dims s) p \ B
  have many : 1 < F.card := by
    have eq := card_sdiff_add_card_inter (row 0 (dims s) p) B
    rw [card_row] at eq
    have := h.gapBound
    have := gap_row (h.positive _) h.insideB hp
    unfold F
    omega
  have mark {q : Point Axis} (hq : q ∈ F) :
      (q 0).toNat < s.width ∧ pos s q = (q 0).toNat + s.width * t ∧
      (base ^^^ readOr b ((q 0).toNat + s.width * t) 0).testBit r = true := by
    obtain ⟨mem,emp⟩ := mem_sdiff.mp hq
    have inside := row_inside hp mem
    have eq : pos s q = (q 0).toNat + s.width * t := by
      obtain ⟨x,_,rfl⟩ := mem_image.mp mem
      rw [pos,update_of_ne (by decide : (1:Axis) ≠ 0),update_of_ne (by decide : (2:Axis) ≠ 0)]
      simp only [p,xyz_y,xyz_z,Int.toNat_natCast,Nat.mod_add_div]
    refine ⟨by have := Grid.coords.mp inside; omega,eq,?_⟩
    rw [Nat.testBit_xor,active,← eq,hb.absent inside emp]
    rfl
  obtain ⟨y,hy,z,hz,ne⟩ := one_lt_card.mp many
  obtain ⟨lo,ey,first⟩ := mark hy
  obtain ⟨hi,ez,last⟩ := mark hz
  apply twice_pass
  refine ⟨_,lo,first,_,hi,last,?_⟩
  intro e
  apply ne
  apply pos_inj (row_inside hp (mem_sdiff.mp hy).1) (row_inside hp (mem_sdiff.mp hz).1)
  rw [ey,ez,e]

theorem blanks_pass (h : Robust 0 (dims s) A B) (hb : Shows s r b B)
    (active : base.testBit r = true) : (blanks s b base).testBit r = true := by
  rw [blanks,interBits_bit]
  refine ⟨active,?_⟩
  intro w hw
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hw
  exact holes_pass h hb active (List.mem_range.mp ht)

end Diffraction.Enumeration.Matrix
