import Mathlib.Data.List.Range
import Mathlib.Data.List.Nodup

/-! The finite manifest on page 17. Jobs here count possible shapes,
univariate axes, and pairs of multivariate factor boxes. The candidate
tests within a job are separate from these counts. -/
set_option autoImplicit false
namespace Diffraction.Enumeration.Manifest

structure Shape where
  width : ℕ
  height : ℕ
  depth : ℕ
  deriving DecidableEq, Repr

def Shape.volume (s : Shape) := s.width * s.height * s.depth

def grid (n : ℕ) (h : ℕ → ℕ) (d : ℕ → ℕ → ℕ) : List Shape :=
  (List.range n).flatMap fun i => (List.range (h i)).flatMap fun j =>
    (List.range (d i j)).map fun k => ⟨i,j,k⟩

theorem mem_grid (n : ℕ) (h : ℕ → ℕ) (d : ℕ → ℕ → ℕ) (s : Shape) :
    s ∈ grid n h d ↔ s.width < n ∧ s.height < h s.width ∧ s.depth < d s.width s.height := by
  obtain ⟨w,y,z⟩ := s
  simp only [grid,List.mem_flatMap,List.mem_map,List.mem_range,Shape.mk.injEq]
  constructor
  · rintro ⟨i,hi,j,hj,k,hk,rfl,rfl,rfl⟩
    exact ⟨hi,hj,hk⟩
  · rintro ⟨hw,hy,hz⟩
    exact ⟨_,hw,_,hy,_,hz,rfl,rfl,rfl⟩

theorem nodup_grid (n : ℕ) (h : ℕ → ℕ) (d : ℕ → ℕ → ℕ) : (grid n h d).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro i _
    apply List.nodup_flatMap.mpr
    constructor
    · intro j _
      exact List.nodup_range.map (fun k k' e => (Shape.mk.inj e).2.2)
    · apply List.nodup_range.pairwise_of_forall_ne
      intro j _ j' _ ne
      apply List.disjoint_left.mpr
      intro t ht ht'
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp ht
      obtain ⟨k',_,eq⟩ := List.mem_map.mp ht'
      exact ne (Shape.mk.inj eq).2.1.symm
  · apply List.nodup_range.pairwise_of_forall_ne
    intro i _ i' _ ne
    apply List.disjoint_left.mpr
    intro t ht ht'
    obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp ht
    obtain ⟨j',_,hj'⟩ := List.mem_flatMap.mp ht'
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hj
    obtain ⟨k',_,eq⟩ := List.mem_map.mp hj'
    exact ne (Shape.mk.inj eq).1.symm

def region (spatial : Bool) (lo hi : ℕ) (s : Shape) : Bool := decide (
  4 ≤ s.width ∧ 2 ≤ s.height ∧
  (if spatial then 2 ≤ s.depth ∧ s.depth ≤ s.height else s.depth = 1) ∧
  lo ≤ s.volume ∧ s.volume ≤ hi ∧ 2*s.width ≤ (s.width-2)*(s.height*s.depth))

def boxes (spatial : Bool) (lo hi : ℕ) : List Shape :=
  (grid (hi/3+1) (fun w => if 4 ≤ w then hi/w+1 else 0)
    (fun _ h => if spatial then h+1 else 2)).filter (region spatial lo hi)

def side (s : Shape) (i : Fin 3) : ℕ :=
  if i = 0 then s.width else if i = 1 then s.height else s.depth

def axes (s : Shape) : List (Fin 3) := [0,1,2].filter (fun i => 4 ≤ side s i)

def multiple (s v : Shape) : Bool := decide (
  3 ≤ v.width ∧ 1 ≤ v.height ∧ 1 ≤ v.depth ∧
  (1 < v.height ∨ 1 < v.depth) ∧
  ((v.width < s.width ∧ v.height < s.height) ∨
    (v.width < s.width ∧ v.depth < s.depth) ∨
    (v.height < s.height ∧ v.depth < s.depth)))

def factors (s : Shape) : List Shape :=
  (grid (s.width+1) (fun _ => s.height+1) (fun _ _ => s.depth+1)).filter (multiple s)

theorem boxes_nodup (spatial : Bool) (lo hi : ℕ) : (boxes spatial lo hi).Nodup :=
  (nodup_grid _ _ _).filter _

theorem axes_nodup (s : Shape) : (axes s).Nodup :=
  (show ([0,1,2] : List (Fin 3)).Nodup by decide).filter _

theorem factors_nodup (s : Shape) : (factors s).Nodup := (nodup_grid _ _ _).filter _

/-- Shape count, axis jobs, factor jobs, and total number of jobs. -/
def counts (spatial : Bool) (lo hi : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let S := boxes spatial lo hi
  let a := (S.map fun s => (axes s).length).sum
  let f := (S.map fun s => (factors s).length).sum
  (S.length,a,f,a+f)

def full (s v : Shape) : Bool := decide (
  1 < v.width ∧ v.width < s.width ∧ 1 < v.height ∧ v.height < s.height ∧
  1 < v.depth ∧ v.depth < s.depth)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem planar : counts false 1 55 = (53,93,619,712) := by decide +kernel
theorem spatial_small : counts true 1 63 = (36,49,597,646) := by decide +kernel
theorem spatial_large : counts true 64 72 = (16,27,485,512) := by decide +kernel

theorem spatial_split :
    let jobs := (boxes true 1 72).flatMap (fun s => (factors s).map (full s))
    jobs.count false = 1044 ∧ jobs.count true = 38 ∧
    ((boxes true 1 72).map fun s => (axes s).length).sum = 76 := by decide +kernel

end Diffraction.Enumeration.Manifest
