import Diffraction.Enumeration.Congruence
import Diffraction.Atlas.Examples

/-! Finite families of actual ordered mask pairs. Each symmetry orbit
contains its verified representative and is disjoint from all the others. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Enumeration.Survey
open Manifest Grid Routing Finset
open Atlas (Entry Presents)

def decode (s : Shape) (p : Atlas.Pair) : Pair := ⟨s,pixels s p.1,pixels s p.2⟩

def orbit (x : Entry) : Finset Pair :=
  ((range (Atlas.sym x.s)).image (Atlas.oriented x)).image (decode x.s)

def pairs (n : ℕ) : Finset Pair :=
  (Atlas.bySize n).toFinset.biUnion orbit

def classes (n : ℕ) : Finset (Finset Pair) :=
  (Atlas.bySize n).toFinset.image orbit

variable {s : Shape} {u v : Pair} {x y : Entry} {n : ℕ}

theorem bound (x : Entry) (k : ℕ) :
    (Atlas.oriented x k).1 < 2^x.s.volume ∧ (Atlas.oriented x k).2 < 2^x.s.volume :=
  ⟨Atlas.marks_small,Atlas.marks_small⟩

theorem orbit_card (hx : x ∈ Atlas.entries) : (orbit x).card = x.orbit := by
  refine (card_image_iff.mpr ?_).trans (Atlas.orbit_size hx)
  intro p hp q hq eq
  obtain ⟨k,_,rfl⟩ := mem_image.mp hp
  obtain ⟨l,_,rfl⟩ := mem_image.mp hq
  exact Prod.ext (Atlas.pixels_inj (bound x k).1 (bound x l).1 (congrArg Pair.A eq))
    (Atlas.pixels_inj (bound x k).2 (bound x l).2 (congrArg Pair.B eq))

theorem mem_orbit (hx : x ∈ Atlas.entries) :
    u ∈ orbit x ↔ u.A ⊆ box (dims u.s) ∧ u.B ⊆ box (dims u.s) ∧ Presents u.s u.A u.B x := by
  constructor
  · intro h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hp
    refine ⟨inside _ _,inside _ _,(Atlas.presents_iff (inside _ _) (inside _ _)).mpr
      ⟨hx,rfl,g,mem_range.mp hg,?_⟩⟩
    simp only [decode,encode_pixels (bound x g).1,encode_pixels (bound x g).2]
  rintro ⟨ha,hb,showing⟩
  obtain ⟨_,e,g,hg,eq⟩ := (Atlas.presents_iff ha hb).mp showing
  refine mem_image.mpr ⟨_,mem_image.mpr ⟨g,mem_range.mpr (e.symm ▸ hg),rfl⟩,?_⟩
  rw [eq,decode,e,pixels_encode ha,pixels_encode hb]

theorem base_mem (hx : x ∈ Atlas.entries) : base x ∈ orbit x := by
  refine mem_image.mpr ⟨_,mem_image.mpr ⟨0,mem_range.mpr ?_,rfl⟩,?_⟩
  · rw [Atlas.sym];split <;> decide
  · rw [Atlas.base_form hx];rfl

theorem disjoint (hx : x ∈ Atlas.entries) (hy : y ∈ Atlas.entries)
    (xu : u ∈ orbit x) (yu : u ∈ orbit y) : x = y := by
  obtain ⟨ha,hb,xp⟩ := (mem_orbit hx).mp xu
  have yp := ((mem_orbit hy).mp yu).2.2
  have member := (Atlas.equivalent (Atlas.all_sorted u.s)).mpr
    ⟨x,(Atlas.presents_iff ha hb).mp xp⟩
  exact ((Atlas.unique_representative ha hb).mp member).unique xp yp

theorem orbit_inj (hx : x ∈ Atlas.entries) (hy : y ∈ Atlas.entries) (e : orbit x = orbit y) :
    x = y := disjoint hx hy (base_mem hx) (e ▸ base_mem hx)

private theorem regions :
    Atlas.shapes.all (fun s => decide (s.depth ≤ s.height ∧
      s.volume ≤ if s.depth = 1 then 55 else 72)) = true := by decide +kernel

theorem mem_bySize :
    x ∈ (Atlas.bySize n).toFinset ↔ x ∈ Atlas.entries ∧ x.s.volume = n := by
  rw [List.mem_toFinset,Atlas.bySize,List.mem_filter,beq_iff_eq]

theorem valid (hx : x ∈ Atlas.entries) (xu : u ∈ orbit x) (vol : x.s.volume = n) : Valid n u := by
  obtain ⟨ha,hb,e⟩ := (mem_orbit hx).mp xu
  have v := orientation e ha hb
  have r := of_decide_eq_true (List.all_eq_true.mp regions x.s (Atlas.has_shape hx))
  rw [e.2.1] at vol r
  exact ⟨vol,r.1,r.2,v.robust,v.joint⟩

theorem orbit_iff (hx : x ∈ Atlas.entries) (vol : x.s.volume = n) :
    u ∈ orbit x ↔ Valid n u ∧ Equivalent u (base x) := by
  constructor
  · intro xu
    have a := valid hx xu vol
    have r := a.2.2.2.1
    exact ⟨a,(symmetry hx r.insideA r.insideB).mp ((mem_orbit hx).mp xu).2.2⟩
  rintro ⟨a,e⟩
  have r := a.2.2.2.1
  exact (mem_orbit hx).mpr ⟨r.insideA,r.insideB,(symmetry hx r.insideA r.insideB).mpr e⟩

theorem mem_pairs (cert : Exhaustive) : u ∈ pairs n ↔ Valid n u := by
  constructor
  · intro hu
    obtain ⟨x,hx,xu⟩ := mem_biUnion.mp hu
    obtain ⟨hx,vol⟩ := mem_bySize.mp hx
    exact valid hx xu vol
  rintro ⟨vol,sort,small,h,j⟩
  obtain ⟨x,e,-⟩ := cert.classified h j sort small
  exact mem_biUnion.mpr ⟨x,mem_bySize.mpr ⟨e.1,by rwa [e.2.1]⟩,
    (mem_orbit e.1).mpr ⟨h.insideA,h.insideB,e⟩⟩

theorem mem_classes (cert : Exhaustive) (T : Finset Pair) :
    T ∈ classes n ↔ ∃ u, Valid n u ∧ ∀ v, (v ∈ T ↔ Valid n v ∧ Equivalent v u) := by
  constructor
  · intro hT
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hT
    obtain ⟨hx,vol⟩ := mem_bySize.mp hx
    exact ⟨_,valid hx (base_mem hx) vol,fun _ => orbit_iff hx vol⟩
  rintro ⟨u,good,he⟩
  obtain ⟨x,hx,xu⟩ := mem_biUnion.mp ((mem_pairs cert).mpr good)
  refine mem_image.mpr ⟨x,hx,?_⟩
  obtain ⟨hx,vol⟩ := mem_bySize.mp hx
  have eq := ((orbit_iff hx vol).mp xu).2
  ext v
  rw [orbit_iff hx vol,he]
  exact and_congr_right' ⟨fun h => h.trans eq.symm,fun h => h.trans eq⟩

end Diffraction.Enumeration.Survey

