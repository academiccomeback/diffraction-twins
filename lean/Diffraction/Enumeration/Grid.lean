import Diffraction.Enumeration.Coverage

/-! Row-major encoding, with x the fastest coordinate. The correspondence
is exact for every shape, including boxes of zero volume. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Enumeration.Grid
open Manifest Routing Finset

def xyz (x y z : ℤ) : Point Axis := fun i => if i = 0 then x else if i = 1 then y else z

@[simp] theorem xyz_x (x y z : ℤ) : xyz x y z 0 = x := rfl
@[simp] theorem xyz_y (x y z : ℤ) : xyz x y z 1 = y := rfl
@[simp] theorem xyz_z (x y z : ℤ) : xyz x y z 2 = z := rfl

def dims (s : Shape) := xyz s.width s.height s.depth

def voxel (s : Shape) (i : ℕ) : Point Axis :=
  xyz (i % s.width : ℕ) (i / s.width % s.height : ℕ) (i / (s.width * s.height) : ℕ)

def pixels (s : Shape) (r : ℕ) : Routing.Mask Axis :=
  ((range s.volume).filter fun i => (r >>> i) &&& 1 = 1).image (voxel s)

def pos (s : Shape) (p : Point Axis) : ℕ :=
  (p 0).toNat + s.width * ((p 1).toNat + s.height * (p 2).toNat)

def encode (s : Shape) (A : Routing.Mask Axis) : ℕ := ∑ p ∈ A, (1 <<< pos s p)

theorem axes (i : Axis) : i = 0 ∨ i = 1 ∨ i = 2 :=
  (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) i

variable {s : Shape} {p q : Point Axis} {i r : ℕ} {A : Routing.Mask Axis}

@[simp] theorem shape_dims (s : Shape) : shape (dims s) = s := by simp [shape,dims]

@[simp] theorem dims_shape {w : Point Axis} (h : ∀ i, 0 ≤ w i) : dims (shape w) = w := by
  funext i
  rcases axes i with rfl | rfl | rfl <;> simp [dims,shape,Int.toNat_of_nonneg (h _)]

theorem coords : p ∈ box (dims s) ↔
    (0 ≤ p 0 ∧ p 0 < s.width) ∧ (0 ≤ p 1 ∧ p 1 < s.height) ∧ (0 ≤ p 2 ∧ p 2 < s.depth) := by
  rw [mem_box]
  constructor
  · intro h
    exact ⟨h 0,h 1,h 2⟩
  · rintro ⟨hx,hy,hz⟩ i
    rcases axes i with rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact hz

theorem voxel_mem (hi : i < s.volume) : voxel s i ∈ box (dims s) := by
  have x : 0 < s.width := by
    by_contra! h
    simp [Shape.volume,Nat.eq_zero_of_le_zero h] at hi
  have y : 0 < s.height := by
    by_contra! h
    simp [Shape.volume,Nat.eq_zero_of_le_zero h] at hi
  rw [coords]
  simp only [voxel,xyz_x,xyz_y,xyz_z,Int.natCast_nonneg,Int.ofNat_lt,true_and]
  exact ⟨Nat.mod_lt _ x,Nat.mod_lt _ y,Nat.div_lt_of_lt_mul hi⟩

theorem pos_lt (hp : p ∈ box (dims s)) : pos s p < s.volume := by
  obtain ⟨hx,hy,hz⟩ := coords.mp hp
  have f {x y a b : ℕ} (h : x < a) (g : y < b) : x + a*y < a*b := by
    have t := Nat.mul_le_mul_left a (Nat.succ_le_of_lt g)
    rw [Nat.mul_succ] at t
    omega
  rw [Shape.volume,Nat.mul_assoc]
  exact f (by omega) (f (by omega) (by omega))

@[simp] theorem pos_voxel (s : Shape) (i : ℕ) : pos s (voxel s i) = i := by
  simp only [pos,voxel,xyz_x,xyz_y,xyz_z,Int.toNat_natCast,
    ← Nat.div_div_eq_div_mul,Nat.mod_add_div]

@[simp] theorem voxel_pos (hp : p ∈ box (dims s)) : voxel s (pos s p) = p := by
  obtain ⟨hx,hy,hz⟩ := coords.mp hp
  have x : (p 0).toNat < s.width := by omega
  have y : (p 1).toNat < s.height := by omega
  have dx : pos s p / s.width = (p 1).toNat + s.height * (p 2).toNat := by
    rw [pos,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt x,zero_add]
  funext i
  rcases axes i with rfl | rfl | rfl
  · rw [voxel,xyz_x,pos,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt x]
    omega
  · rw [voxel,xyz_y,dx,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt y]
    omega
  · rw [voxel,xyz_z,← Nat.div_div_eq_div_mul,dx,Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt y,zero_add]
    omega

theorem pos_inj (hp : p ∈ box (dims s)) (hq : q ∈ box (dims s))
    (e : pos s p = pos s q) : p = q := by
  simpa only [voxel_pos hp,voxel_pos hq] using congrArg (voxel s) e

theorem inside (s : Shape) (r : ℕ) : pixels s r ⊆ box (dims s) := by
  intro p hp
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
  exact voxel_mem (mem_range.mp (mem_filter.mp hi).1)

theorem bit_iff : (r >>> i) &&& 1 = 1 ↔ r.testBit i = true := by
  rw [Nat.and_one_is_mod,Nat.shiftRight_eq_div_pow,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]

theorem mem_pixels : p ∈ pixels s r ↔ p ∈ box (dims s) ∧ r.testBit (pos s p) = true := by
  constructor
  · intro hp
    refine ⟨inside _ _ hp,?_⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    rw [pos_voxel]
    exact bit_iff.mp (mem_filter.mp hi).2
  · rintro ⟨h,t⟩
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_range.mpr (pos_lt h),bit_iff.mpr t⟩,voxel_pos h⟩

theorem voxel_pixels (hi : i < s.volume) :
    voxel s i ∈ pixels s r ↔ r.testBit i = true := by
  rw [mem_pixels,pos_voxel,and_iff_right (voxel_mem hi)]

private theorem powers_lt (D : Finset ℕ) (n : ℕ) (h : ∀ j ∈ D, j < n) :
    ∑ j ∈ D, 2^j < (2:ℕ)^n := by
  have eq : ∑ j ∈ range n, (2:ℕ)^j + 1 = 2^n := by
    clear h
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,pow_succ]; omega
  exact lt_of_le_of_lt (sum_le_sum_of_subset (show D ⊆ range n from fun _ hj =>
    mem_range.mpr (h _ hj))) (Nat.lt_of_succ_le eq.le)

theorem bit_powers (D : Finset ℕ) (i : ℕ) :
    (∑ j ∈ D, (2:ℕ)^j).testBit i = true ↔ i ∈ D := by
  induction D using Finset.induction_on_max with
  | empty => simp
  | insert a D h ih =>
    rw [sum_insert (fun e => (Nat.lt_irrefl a) (h a e)),Nat.add_comm,
      ← Nat.or_two_pow_eq_add_of_lt (powers_lt D a h),Nat.testBit_or,
      Bool.or_eq_true,ih,Nat.testBit_two_pow,decide_eq_true_eq,mem_insert]
    exact or_comm.trans (or_congr eq_comm Iff.rfl)

theorem encode_image (ha : A ⊆ box (dims s)) :
    encode s A = ∑ j ∈ A.image (pos s), (2:ℕ)^j := by
  rw [sum_image (fun _ hp _ hq e => pos_inj (ha hp) (ha hq) e)]
  simp [encode,Nat.shiftLeft_eq]

theorem encode_lt (ha : A ⊆ box (dims s)) : encode s A < 2^s.volume := by
  rw [encode_image ha]
  apply powers_lt
  intro i hi
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
  exact pos_lt (ha hp)

theorem bit_encode (ha : A ⊆ box (dims s)) (i : ℕ) :
    (encode s A).testBit i = true ↔ voxel s i ∈ A := by
  rw [encode_image ha,bit_powers,mem_image]
  constructor
  · rintro ⟨p,hp,rfl⟩
    rwa [voxel_pos (ha hp)]
  · exact fun h => ⟨_,h,pos_voxel s i⟩

theorem mem_encode (ha : A ⊆ box (dims s)) (hp : p ∈ box (dims s)) :
    (encode s A).testBit (pos s p) = true ↔ p ∈ A := by
  rw [bit_encode ha,voxel_pos hp]

@[simp] theorem pixels_encode (ha : A ⊆ box (dims s)) : pixels s (encode s A) = A := by
  ext p
  rw [mem_pixels]
  exact ⟨fun h => (mem_encode ha h.1).mp h.2,fun h => ⟨ha h,(mem_encode ha (ha h)).mpr h⟩⟩

@[simp] theorem encode_pixels (hr : r < 2^s.volume) : encode s (pixels s r) = r := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < s.volume
  · exact Bool.eq_iff_iff.mpr ((bit_encode (inside _ _) i).trans (voxel_pixels hi))
  · have p := Nat.pow_le_pow_right (by decide : 0 < 2) (not_lt.mp hi)
    rw [Nat.testBit_lt_two_pow (hr.trans_le p),Nat.testBit_lt_two_pow
      ((encode_lt (inside s r)).trans_le p)]

end Diffraction.Enumeration.Grid
