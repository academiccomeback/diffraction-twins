import Diffraction.Optics.Layers
import Diffraction.Atlas.Translation

set_option autoImplicit false
noncomputable section
namespace Diffraction.Optics
open Atlas
open Finset Routing

open Enumeration Enumeration.Manifest Enumeration.Grid


/-! Compress the two transverse coordinates to one without assuming
the compression is injective on differences. Ordered lags project by
an integer linear map, so this is a necessary test, never a converse. -/

variable {s : Shape} {m : ℕ} {p q : Point Axis} {A B : Routing.Mask Axis}

def planeIndex (s : Shape) (p : Point Axis) := p 0 + s.width * p 1

def front (s : Shape) (r t : ℕ) (p : Point Axis) :=
  r ^ (planeIndex s p).toNat * t ^ (p 2).toNat

def back (s : Shape) (r t : ℕ) (p : Point Axis) :=
  r ^ ((area s : ℤ)-1-planeIndex s p).toNat * t ^ (1-p 2).toNat

def weight (s : Shape) (r t : ℕ) (p : Point Axis) :=
  r ^ ((area s : ℤ)-1+planeIndex s p).toNat * t ^ (1+p 2).toNat

theorem locate (hp : p ∈ box (dims s)) :
    planeIndex s p = (↑(pos s p % area s) : ℤ) := by
  have z : ((pos s p / area s : ℕ) : ℤ) = p 2 := congrFun (voxel_pos hp) 2
  have eq := Nat.mod_add_div (pos s p) (area s)
  have cast : (↑(pos s p % area s) : ℤ) + (area s : ℤ) * ↑(pos s p / area s) = pos s p := by
    exact_mod_cast eq
  rw [z,← form_pos hp,Atlas.form,area] at cast
  unfold planeIndex area
  push_cast at *
  linarith

theorem in_plane (hp : p ∈ box (dims s)) :
    0 ≤ planeIndex s p ∧ planeIndex s p < area s := by
  have a : 0 < area s := by
    have h := coords.mp hp
    exact Nat.mul_pos (by omega) (by omega)
  rw [locate hp]
  exact ⟨by omega,Int.ofNat_lt.mpr (Nat.mod_lt _ a)⟩

theorem weight_eq (depth : s.depth = 2) (r t : ℕ)
    (hp : p ∈ box (dims s)) (hq : q ∈ box (dims s)) :
    weight s r t (p-q) = front s r t p * back s r t q := by
  have u := in_plane hp
  have v := in_plane hq
  have h := (coords.mp hp).2.2
  have e := (coords.mp hq).2.2
  have sub : planeIndex s (p-q) = planeIndex s p - planeIndex s q := by
    simp only [planeIndex,Pi.sub_apply]
    ring
  rw [weight,sub,Pi.sub_apply,front,back,mul_mul_mul_comm,← pow_add,← pow_add]
  congr 2 <;> omega

theorem product_eq (depth : s.depth = 2) (r t : ℕ) (u : A ⊆ box (dims s)) :
    (∑ p ∈ A, front s r t p) * (∑ p ∈ A, back s r t p) =
    ((Enumeration.lags A).map (weight s r t)).sum := by
  rw [Enumeration.lags,Multiset.map_map]
  change _ = ∑ z ∈ A ×ˢ A, weight s r t (z.1-z.2)
  rw [sum_product,sum_mul]
  apply sum_congr rfl
  intro p hp
  rw [mul_sum]
  exact sum_congr rfl fun q hq => (weight_eq depth r t (u hp) (u hq)).symm

theorem split_sum (depth : s.depth = 2) (m : ℕ) (f : Point Axis → ℕ) :
    (∑ p ∈ pixels s m, f p) =
    votes (area s) (low (area s) m) (fun i => f (voxel s i)) +
    votes (area s) (high (area s) m) (fun i => f (voxel s (area s+i))) := by
  rw [← split_votes (area s) m (fun i => f (voxel s i)),← volume_two depth,
    votes,← total_sum,← pixels_sum s m (fun i => f (voxel s i))]
  exact sum_congr rfl fun p hp => by rw [voxel_pos (inside _ _ hp)]

theorem locate_pair (depth : s.depth = 2) {i : ℕ} (hi : i < area s) :
    planeIndex s (voxel s i) = i ∧ voxel s i 2 = 0 ∧
    planeIndex s (voxel s (area s+i)) = i ∧ voxel s (area s+i) 2 = 1 := by
  have v := volume_two depth
  rw [locate (voxel_mem (by omega : i < s.volume)),pos_voxel,Nat.mod_eq_of_lt hi,
    locate (voxel_mem (by omega : area s+i < s.volume)),pos_voxel,Nat.add_mod_left,
    Nat.mod_eq_of_lt hi]
  change _ ∧ ((i / area s : ℕ) : ℤ) = 0 ∧ _ ∧ (((area s + i) / area s : ℕ) : ℤ) = 1
  rw [Nat.div_eq_of_lt hi,add_comm (area s),Nat.add_div_right _ (by omega),
    Nat.div_eq_of_lt hi]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem votes_congr {n a : ℕ} {f g : ℕ → ℕ} (e : ∀ i < n, f i = g i) :
    votes n a f = votes n a g := by
  exact sum_congr rfl fun i hi => by rw [e i (mem_range.mp hi)]

theorem votes_factor (n a t : ℕ) (f : ℕ → ℕ) :
    votes n a (fun i => f i * t) = votes n a f * t := by
  simp only [votes,sum_mul,ite_mul,zero_mul]

theorem front_sum (depth : s.depth = 2) (m r t : ℕ) :
    (∑ p ∈ pixels s m, front s r t p) =
    value r (area s) (low (area s) m) + value r (area s) (high (area s) m) * t := by
  rw [split_sum depth,value,value,← votes_factor]
  congr 1
  · refine votes_congr fun i hi => ?_
    obtain ⟨x,y,_,_⟩ := locate_pair depth hi
    simp [front,x,y]
  refine votes_congr fun i hi => ?_
  obtain ⟨_,_,x,y⟩ := locate_pair depth hi
  simp [front,x,y]

theorem back_sum (depth : s.depth = 2) (m r t : ℕ) :
    (∑ p ∈ pixels s m, back s r t p) =
    value r (area s) (rev (area s) (low (area s) m)) * t +
    value r (area s) (rev (area s) (high (area s) m)) := by
  rw [split_sum depth,value,value,reflected_votes,reflected_votes,← votes_factor]
  congr 1
  · refine votes_congr fun i hi => ?_
    obtain ⟨x,y,_,_⟩ := locate_pair depth hi
    simp only [back,x,y,sub_zero,Int.toNat_one,pow_one]
    rw [show ((area s : ℤ) - 1 - i).toNat = area s - 1 - i by omega]
  refine votes_congr fun i hi => ?_
  obtain ⟨_,_,x,y⟩ := locate_pair depth hi
  simp only [back,x,y,sub_self,Int.toNat_zero,pow_zero,mul_one]
  rw [show ((area s : ℤ) - 1 - i).toNat = area s - 1 - i by omega]

end Diffraction.Optics
