import Diffraction.Atlas.P25Factor
import Diffraction.Enumeration.Sections

/-! A separate area test uses no resilience assumption. A full row
in one mask and an empty column in the other force both factors to vary in each
coordinate. A flat factor would preserve the populations of sections,
possibly after central inversion. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Family.Small
open Routing Enumeration Enumeration.Manifest Enumeration.Grid Enumeration.Matrix
open Finset

def plane (w h : ℕ) : Shape := ⟨w,h,1⟩

def Solid (w h : ℕ) (A : Routing.Mask Axis) : Prop :=
  ∃ y : ℕ, y < h ∧ ∀ i : ℕ, i < w → xyz i y 0 ∈ A

def Hollow (w : ℕ) (B : Routing.Mask Axis) : Prop :=
  ∃ x : ℕ, x < w ∧ ∀ p ∈ B, p 0 ≠ (x:ℤ)

structure Situation (w h : ℕ) (A B : Routing.Mask Axis) : Prop where
  first : A ⊆ box (dims (plane w h))
  second : B ⊆ box (dims (plane w h))
  same : Homometric A B
  contacts : Match 0 (dims (plane w h)) A B
  solid : Solid w h A
  hollow : Hollow w B

variable {w h : ℕ} {A B : Routing.Mask Axis} {u v : Index Axis} {U V : Poly Axis ℤ}

theorem Situation.width (a : Situation w h A B) : 0 < w := by
  obtain ⟨x,hx,_⟩ := a.hollow
  omega

theorem Situation.height (a : Situation w h A B) : 0 < h := by
  obtain ⟨y,hy,_⟩ := a.solid
  omega

theorem Situation.positive (a : Situation w h A B) (i : Axis) : 0 < dims (plane w h) i := by
  have := a.width
  have := a.height
  rcases Grid.axes i with rfl | rfl | rfl <;> simp [dims,plane] <;> omega

theorem coordinate {p : Point Axis} (hp : p ∈ box (dims (plane w h))) :
    p = xyz (p 0) (p 1) 0 := by
  funext i
  rcases Grid.axes i with rfl | rfl | rfl
  · rfl
  · rfl
  · have b := (coords.mp hp).2.2
    simp only [plane,Nat.cast_one] at b
    rw [xyz_z]
    omega

theorem Hollow.invert (a : Hollow w B) (s : Shape) (e : s.width = w) :
    Hollow w (inverted (dims s) B) := by
  obtain ⟨x,hx,blank⟩ := a
  refine ⟨w-1-x,by omega,?_⟩
  intro p hp
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  have := blank q hq
  simp only [mirror,dims,xyz_x,e]
  omega

private theorem active (hb : B ⊆ box (dims (plane w h)))
    (solid : Solid w h A) (hollow : Hollow w B)
    (f : Factors (cap (dims (plane w h))) (code ℤ A) (code ℤ B) u v U V)
    (i : Axis) (hi : i = 0 ∨ i = 1) : 0 < v i := by
  by_contra! zero
  have flat : Flat {i} v := by
    intro j hj
    rw [mem_singleton.mp hj]
    omega
  obtain ⟨x,hx,blank⟩ := hollow
  obtain ⟨y,hy,full⟩ := solid
  let r := xyz x y 0
  have same := (f.sections flat (index r)).equal_count
  rw [slice_code,slice_code,code_ones,code_ones,Int.natCast_inj] at same
  refine (ne_of_lt ?_) same.symm
  apply card_lt_card
  rw [ssubset_iff_of_subset]
  · refine ⟨r,mem_filter.mpr ⟨full x hx,fun _ _ => rfl⟩,?_⟩
    exact fun mem => blank r (mem_filter.mp mem).1 rfl
  intro p hp
  obtain ⟨mem,slice⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨?_,slice⟩
  have e := slice i (mem_singleton_self _)
  have b := coords.mp (hb mem)
  simp only [plane] at b
  rcases hi with rfl | rfl
  · simp only [index_apply,r,xyz_x,Int.toNat_natCast] at e
    exact (blank p mem (by omega)).elim
  · simp only [index_apply,r,xyz_y,Int.toNat_natCast] at e
    have q := full (p 0).toNat (by omega)
    rw [Int.toNat_of_nonneg b.1.1,show (y:ℤ) = p 1 by omega,← coordinate (hb mem)] at q
    exact q

structure Instance (w h : ℕ) (A B : Routing.Mask Axis) (u v : Index Axis)
    (U V : Poly Axis ℤ) : Prop where
  problem : Situation w h A B
  signed : Factors (cap (dims (plane w h))) (code ℤ A) (code ℤ B) u v U V
  binary : Factors (cap (dims (plane w h))) (code Bit A) (code Bit B) u v (parity U) (parity V)
  inputs : Inputs u v (parity U) (parity V)
  thickU : 0 < u 0 ∧ 0 < u 1
  thickV : 2 ≤ v 0 ∧ 0 < v 1

theorem Situation.frame (a : Situation w h A B) :
    ∃ u v U V, Instance w h A B u v U V := by
  obtain ⟨y,_,full⟩ := a.solid
  obtain ⟨x,hx,blank⟩ := a.hollow
  have hp := full 0 a.width
  have pop : Enumeration.ones (code ℤ A) = Enumeration.ones (code ℤ B) := by
    rw [code_ones,code_ones,population a.same]
  have nz : Enumeration.ones (code ℤ A) ≠ 0 := by
    rw [code_ones]
    have := card_pos.mpr (show A.Nonempty from ⟨_,hp⟩)
    omega
  obtain ⟨u,v,U,V,f⟩ := Atlas.P25.padded (fits_code ℤ a.first) (fits_code ℤ a.second)
    (autocorrelation ℤ a.first a.second a.same) pop nz
  have other := f.other_orientation
  rw [← code_inverted _ a.second] at other
  have uAct := active (inverted_inside a.second) a.solid (a.hollow.invert _ rfl) other
  have vAct := active a.second a.solid a.hollow f
  have b := f.change_ring (Int.castRingHom Bit)
  rw [map_code,map_code] at b
  have low : Touch (code Bit A) 0 0 := by
    simpa using touch_code (R:=Bit) a.first hp 0
  have ends := first_code Bit a.first a.second a.contacts
  have diff : code Bit A ≠ code Bit B := by
    intro eq
    have e := code_eq a.first a.second eq
    exact blank _ (e ▸ full x hx) rfl
  exact ⟨u,v,U,V,a,f,b,⟨b.fitU,b.fitV,b.contacts low ends⟩,⟨uAct 0 (.inl rfl),uAct 1 (.inr rfl)⟩,
    b.wide low ends diff,vAct 1 (.inr rfl)⟩

theorem Instance.sizes (a : Instance w h A B u v U V) :
    4 ≤ w ∧ 3 ≤ h ∧ 3 ≤ (lengths v).width ∧ (lengths v).width < w ∧
    2 ≤ (lengths v).height ∧ (lengths v).height < h ∧ (lengths v).depth = 1 := by
  have e := factor_lengths a.signed a.problem.positive
  have hx := e 0
  have hy := e 1
  have hz := e 2
  have := a.thickU
  have := a.thickV
  simp only [lengths,dims,plane,xyz_x,xyz_y,xyz_z,Int.toNat_natCast] at hx hy hz ⊢
  omega

end Diffraction.Family.Small
