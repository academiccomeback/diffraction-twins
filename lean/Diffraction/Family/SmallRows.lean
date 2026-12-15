import Diffraction.Family.SmallBox
import Diffraction.Family.Classification

/-! For a depth-one box the two descriptions, finite masks and planar
Laurent polynomials, have the same exact integer lag counts. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Family.Small
open General Three Routing Enumeration Enumeration.Manifest Enumeration.Grid Finset
variable {w h : ℕ} {M N : Routing.Mask Axis} {p q : XY}

def asPlane (M : Routing.Mask Axis) : XY := ∑ x ∈ M, dot (x 0) (x 1) 1

theorem asPlane_at (hm : M ⊆ box (dims (plane w h))) (x y : ℤ) :
    atXY (asPlane M) x y = flag (xyz x y 0 ∈ M) := by
  rw [asPlane,atXY_sum]
  have only (p : Point Axis) (hp : p ∈ M) : p 0 = x ∧ p 1 = y ↔ p = xyz x y 0 := by
    constructor
    · rintro ⟨rfl,rfl⟩
      exact coordinate (hm hp)
    · rintro rfl
      exact ⟨rfl,rfl⟩
  by_cases e : xyz x y 0 ∈ M
  · rw [sum_eq_single_of_mem _ e,flag_true e,dot_at,if_pos ⟨rfl,rfl⟩]
    intro p hp ne
    rw [dot_at,if_neg (mt (only p hp).mp ne)]
  · rw [flag_false e]
    apply sum_eq_zero
    intro p hp
    rw [dot_at,if_neg]
    exact fun f => e ((only p hp).mp f ▸ hp)

theorem asPlane_box (hm : M ⊆ box (dims (plane w h))) : InBox w h (asPlane M) := by
  intro x y v
  rw [asPlane_at hm,flag_ne] at v
  obtain ⟨a,b,_⟩ := coords.mp (hm v)
  exact ⟨a.1,a.2,b⟩

theorem asPlane_binary (hm : M ⊆ box (dims (plane w h))) : Binary (asPlane M) := by
  intro x y
  rw [asPlane_at hm]
  by_cases q : xyz x y 0 ∈ M
  · exact .inr (flag_true q)
  · exact .inl (flag_false q)

theorem asPlane_lag (hm : M ⊆ box (dims (plane w h))) (d : Point Axis) :
    (correlation M d : ℤ) =
      if d 2 = 0 then atXY (corr (asPlane M)) (d 0) (d 1) else 0 := by
  have zero {p} (hp : p ∈ M) : p 2 = 0 := by rw [coordinate (hm hp),xyz_z]
  rw [correlation,card_filter,Nat.cast_sum,sum_product]
  split
  · next dz =>
    rw [corr,asPlane,map_sum,sum_mul,atXY_sum]
    apply sum_congr rfl
    intro p hp
    rw [mul_sum,atXY_sum]
    apply sum_congr rfl
    intro q hq
    have iff : d = p-q ↔ p 0 + -q 0 = d 0 ∧ p 1 + -q 1 = d 1 := by
      constructor
      · rintro rfl
        simp [sub_eq_add_neg]
      · rintro ⟨a,b⟩
        funext i
        rcases Grid.axes i with rfl | rfl | rfl <;>
          simp [sub_eq_add_neg,a,b,dz,zero hp,zero hq]
    rw [dot_turn,dot_mul,dot_at]
    simp only [Nat.cast_ite,Nat.cast_zero,Nat.cast_one,mul_one,iff]
  · next dz =>
    apply sum_eq_zero
    intro p hp
    apply sum_eq_zero
    intro q hq
    have ne : d ≠ p-q := by
      rintro rfl
      simp [zero hp,zero hq] at dz
    simp [ne]

theorem asPlane_same (hm : M ⊆ box (dims (plane w h))) (hn : N ⊆ box (dims (plane w h))) :
    Homometric M N ↔ corr (asPlane M) = corr (asPlane N) := by
  constructor
  · intro e
    apply plane_ext
    intro x y
    have eq := congrArg (fun u : ℕ => (u:ℤ)) (e (xyz x y 0))
    simpa only [asPlane_lag hm,asPlane_lag hn,xyz_x,xyz_y,xyz_z,↓reduceIte] using eq
  · intro e d
    apply Int.ofNat_inj.mp
    rw [asPlane_lag hm,asPlane_lag hn,e]

/-- The solid row and empty column can be anywhere in the box. -/
structure Design (w h : ℕ) (p q : XY) : Prop where
  boxA : InBox w h p
  boxB : InBox w h q
  binaryA : Binary p
  binaryB : Binary q
  ends : ∀ x y : ℤ, x = 0 ∨ x = (w:ℤ)-1 → atXY p x y = atXY q x y
  homometric : corr p = corr q
  full : ∃ y : ℕ, y < h ∧ ∀ x : ℕ, x < w → atXY p x y = 1
  empty : ∃ x : ℕ, x < w ∧ ∀ y : ℤ, atXY q x y = 0

theorem Situation.design (a : Situation w h M N) : Design w h (asPlane M) (asPlane N) := by
  refine ⟨asPlane_box a.first,asPlane_box a.second,asPlane_binary a.first,
    asPlane_binary a.second,?_,(asPlane_same a.first a.second).mp a.same,?_,?_⟩
  · intro x y hx
    rw [asPlane_at a.first,asPlane_at a.second]
    apply flag_congr
    apply a.contacts
    simp only [xyz_x,dims,plane]
    omega
  · obtain ⟨y,hy,full⟩ := a.solid
    refine ⟨y,hy,fun i hi => ?_⟩
    rw [asPlane_at a.first,flag_true (full i hi)]
  · obtain ⟨x,hx,empty⟩ := a.hollow
    refine ⟨x,hx,fun y => ?_⟩
    rw [asPlane_at a.second]
    exact flag_false (fun h => empty _ h rfl)

def asMask (w h : ℕ) (p : XY) :=
  (box (dims (plane w h))).filter (fun z => atXY p (z 0) (z 1) = 1)

theorem asMask_inside (w h : ℕ) (p : XY) : asMask w h p ⊆ box (dims (plane w h)) :=
  filter_subset _ _

theorem asMask_mem {x y : ℤ} (hp : InBox w h p) :
    xyz x y 0 ∈ asMask w h p ↔ atXY p x y = 1 := by
  rw [asMask,mem_filter,xyz_x,xyz_y]
  refine and_iff_right_of_imp ?_
  intro e
  obtain ⟨a,b,c,d⟩ := hp x y (ne_zero_of_eq_one e)
  rw [coords]
  exact ⟨⟨a,b⟩,⟨c,d⟩,by simp [plane]⟩

theorem asMask_plane (hp : InBox w h p) (bp : Binary p) : asPlane (asMask w h p) = p := by
  apply plane_ext
  intro x y
  rw [asPlane_at (asMask_inside _ _ _),asMask_mem hp]
  rcases bp x y with e|e <;> simp [e,flag]

theorem Design.situation (a : Design w h p q) : Situation w h (asMask w h p) (asMask w h q) := by
  refine ⟨asMask_inside _ _ _,asMask_inside _ _ _,?_,?_,?_,?_⟩
  · rw [asPlane_same (asMask_inside _ _ _) (asMask_inside _ _ _),
      asMask_plane a.boxA a.binaryA,asMask_plane a.boxB a.binaryB]
    exact a.homometric
  · intro z hz
    have eq : z 0 = 0 ∨ z 0 = (w:ℤ)-1 := by
      simp only [dims,plane,xyz_x] at hz
      omega
    simp only [asMask,mem_filter,a.ends _ _ eq]
  · obtain ⟨y,hy,full⟩ := a.full
    exact ⟨y,hy,fun i hi => (asMask_mem a.boxA).mpr (full i hi)⟩
  · obtain ⟨x,hx,empty⟩ := a.empty
    refine ⟨x,hx,?_⟩
    intro z hz e
    have t := (mem_filter.mp hz).2
    rw [e,empty] at t
    contradiction

theorem three_rows (a : Design w 3 p q) (hw : w ≤ 12) :
    w = 12 ∧ SameClass w p q (A 1 1) (B 1 1) := by
  obtain ⟨x,hx,blank⟩ := a.empty
  let g := (emptyColumns w q).card
  have hg : 0 < g := card_pos.mpr ⟨x,(empty_iff a.boxB x).mpr ⟨hx,blank⟩⟩
  have d : Admissible w g p q :=
    ⟨by omega,a.boxA,a.boxB,a.binaryA,a.binaryB,a.ends,a.homometric,a.full,rfl⟩
  have hg' : g ≤ 11 := by have := (width_squared d hg).1; omega
  have min := width_min d
  rw [finite_width g hg hg'] at min
  have eq : g = 1 := by omega
  have width : w = 12 := by omega
  rw [eq] at d
  rw [width] at d ⊢
  have classify {r s : XY} (t : Admissible 12 1 r s) :=
    (finite_alternative t (by decide) (by decide) le_rfl).resolve_right (by omega)
  exact ⟨rfl,class_of_match d (width_example 1) (by decide) (classify d) (classify (width_example 1))⟩

end Diffraction.Family.Small
