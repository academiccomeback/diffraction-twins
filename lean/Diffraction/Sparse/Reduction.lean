import Diffraction.Sparse.Universe
import Diffraction.Optics.Correct

set_option autoImplicit false
noncomputable section
namespace Diffraction.Sparse
open Atlas Optics
open Finset Routing

open Enumeration Enumeration.Manifest Enumeration.Grid


/-! Exhaustion by rank. In each proposed tie we discard the right
label. The catalogue supplies as many distinct readings as there are
labels left. Hence the reading is injective on the remaining labels.
We test the full autocorrelation on the proposed ties only. -/

abbrev Ties := List (ℕ × ℕ)

def discard (l : Ties) : Finset Label :=
  (l.map fun p => (true,p.2)).toFinset

def core (x : Entry) (l : Ties) := labels x \ discard l

def tests (x : Entry) (l : Ties) :=
  decide (l.map fun p => (true,p.2)).Nodup &&
    l.all fun p =>
      decide (p.1 < 2^x.s.volume ∧ wt x.s.volume (fromSide x false) p.1 ≤ 3 ∧
        p.2 < 2^x.s.volume ∧ wt x.s.volume (fromSide x true) p.2 ≤ 3 ∧
        projection x.s.volume p.1 = projection x.s.volume p.2) && confirmed x p.1 p.2

variable {x : Entry} {l : Ties} {a b n lo hi : ℕ}

theorem discarded_card (t : tests x l = true) : (discard l).card = l.length := by
  simp only [tests,Bool.and_eq_true,decide_eq_true_eq] at t
  rw [discard,List.toFinset_card_of_nodup t.1,List.length_map]

theorem left_mem (p : (false,a) ∈ labels x) : (false,a) ∈ core x l := by
  refine mem_sdiff.mpr ⟨p,?_⟩
  simp [discard]

theorem tie (t : tests x l = true) (m : (a,b) ∈ l) :
    (false,a) ∈ core x l ∧ (true,b) ∈ labels x ∧
    reading x (false,a) = reading x (true,b) ∧ confirmed x a b = true := by
  have v := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp t).2 (a,b) m
  simp only [Bool.and_eq_true,decide_eq_true_eq] at v
  obtain ⟨⟨p,q,r,s,w⟩,e⟩ := v
  exact ⟨left_mem (labels_iff.mpr ⟨p,q⟩),labels_iff.mpr ⟨r,s⟩,w,e⟩

theorem discarded {z : Label} (m : z ∈ discard l) :
    ∃ a b, (a,b) ∈ l ∧ z = (true,b) := by
  obtain ⟨⟨a,b⟩,p,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
  exact ⟨a,b,p,rfl⟩

theorem core_card (t : tests x l = true) :
    (core x l).card = 2 * (∑ j ∈ range 4, x.s.volume.choose j) - l.length := by
  have sub : discard l ⊆ labels x := by
    intro z hz
    obtain ⟨a,b,p,rfl⟩ := discarded hz
    exact (tie t p).2.1
  rw [core,card_sdiff_of_subset sub,labels_card,discarded_card t]

theorem core_image (t : tests x l = true) :
    (labels x).image (reading x) ⊆ (core x l).image (reading x) := by
  intro k hk
  obtain ⟨z,p,rfl⟩ := mem_image.mp hk
  by_cases m : z ∈ discard l
  · obtain ⟨a,b,q,rfl⟩ := discarded m
    obtain ⟨u,_,w,_⟩ := tie t q
    exact mem_image.mpr ⟨_,u,w⟩
  exact mem_image.mpr ⟨z,mem_sdiff.mpr ⟨p,m⟩,rfl⟩

theorem distinct (h : x ∈ entries) (c : Catalog x n lo hi) :
    n ≤ ((labels x).image (reading x)).card := by
  obtain ⟨_,s,rfl,hv⟩ := catalog_sound c
  refine card_le_card ?_
  intro k hk
  obtain ⟨_,_,u,rfl⟩ := hv k hk
  exact mem_image.mpr ⟨_,post_member h u,code_read x u⟩

theorem collapse (h : x ∈ entries) (c : Catalog x n lo hi)
    (t : tests x l = true)
    (count : 2 * (∑ j ∈ range 4, x.s.volume.choose j) - l.length = n) :
    Set.InjOn (reading x) ↑(core x l) := by
  refine card_image_iff.mp (le_antisymm card_image_le ?_)
  rw [core_card t,count]
  exact (distinct h c).trans (card_le_card (core_image t))

theorem recover (t : tests x l = true) (inj : Set.InjOn (reading x) ↑(core x l))
    (p : (false,a) ∈ labels x) (q : (true,b) ∈ labels x)
    (e : reading x (false,a) = reading x (true,b)) : confirmed x a b = true := by
  by_cases m : (true,b) ∈ discard l
  · obtain ⟨u,v,k,eq⟩ := discarded m
    have be := (Prod.mk.inj eq).2
    subst v
    obtain ⟨pos,_,same,confirm⟩ := tie t k
    have eq := inj (left_mem p) pos (e.trans same.symm)
    have ae := (Prod.mk.inj eq).2
    rwa [ae]
  have bad := inj (left_mem p) (mem_sdiff.mpr ⟨q,m⟩) e
  cases bad

theorem covers (h : x ∈ entries) (c : Catalog x n lo hi)
    (t : tests x l = true) (rad : radius x.id = 3) (v : x.s.volume < 128)
    (count : 2 * (∑ j ∈ range 4, x.s.volume.choose j) - l.length = n) :
    Covers x := by
  intro P Q o
  have p := labels_post (x:=x) false o.insideP (rad ▸ o.first)
  have q := labels_post (x:=x) true o.insideQ (rad ▸ o.second)
  apply confirmation h v o
  exact recover t (collapse h c t count) p q (required o.insideP o.insideQ o.same)

end Diffraction.Sparse
