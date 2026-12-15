import Diffraction.Atlas.Physical

set_option autoImplicit false
noncomputable section
namespace Diffraction.Atlas
open Finset Routing

open Enumeration Enumeration.Manifest Enumeration.Grid


/-! Page 25 totals in the coordinate model. For a copy we prove
agreement of both circuit states directly from the geometric map. -/

def copyReturns (x : Entry) := (copies x).toFinset.image (unpack x)

variable {x : Entry} {P Q : Routing.Mask Axis} {w : Point Axis}

theorem copy_count (h : x ∈ entries) :
    (copyReturns x).card = (copies x).length := by
  have sub : Set.InjOn (unpack x) ↑(copies x).toFinset := by
    apply (unpack_injective h).mono
    intro p hp
    exact List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hp)).1
  exact (card_image_iff.mpr sub).trans
    (List.toFinset_card_of_nodup ((summary h).distinct.filter _))

theorem copy_iff (h : x ∈ entries) (c : Covers x) (r : radius x.id = 6) :
    (P,Q) ∈ copyReturns x ↔ Optical x 6 P Q ∧ TrivialPair P Q := by
  rw [← r]
  constructor
  · intro m
    obtain ⟨p,mem,eq⟩ := mem_image.mp m
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    have v := List.mem_toFinset.mp mem
    have u := (List.mem_filter.mp v).1
    exact ⟨((summary h).valid _ u).matchPower,(copies_iff h r u).mp v⟩
  rintro ⟨o,t⟩
  have v := (copies_iff h r (c o)).mpr (by
    simp only [pixels_encode o.insideP,pixels_encode o.insideQ]
    exact t)
  exact mem_image.mpr ⟨_,List.mem_toFinset.mpr v,
    Prod.ext (pixels_encode o.insideP) (pixels_encode o.insideQ)⟩

theorem symmetric_copy (t : TrivialPair P Q) : TrivialPair Q P := by
  rcases t with ⟨d,rfl⟩|⟨d,rfl⟩
  · exact .inl ⟨-d,by rw [image_image];simp⟩
  exact .inr ⟨d,by rw [image_image];simp⟩

theorem copy_path (t : TrivialPair P Q) (b : Q ⊆ box w)
    (h : Cross 0 Face w P) : Cross 0 Face w Q := by
  apply Recovery.cross_transport h (fun _ m => mem_box.mp (b m) 0)
  rcases t with ⟨d,rfl⟩|⟨d,rfl⟩
  · exact .inl ⟨d,fun _ m => mem_image_of_mem _ m⟩
  exact .inr ⟨d,fun _ m => mem_image_of_mem _ m⟩

theorem copy_states (t : TrivialPair P Q) (a : P ⊆ box w) (b : Q ⊆ box w) :
    Cross 0 Face w P ↔ Cross 0 Face w Q :=
  ⟨copy_path t b,copy_path (symmetric_copy t) a⟩

def tally (k : ℕ) :=
  let r := entries.filter (fun x => radius x.id == k)
  (r.length, (r.map (fun x => (allReturns x).card)).sum,
   (r.map (fun x => (workingReturns x).card)).sum,
   (r.filter (fun x => (workingReturns x).card != 0)).length)

theorem tally_correct (k : ℕ) : tally k = breakdown k := by
  let r := entries.filter (fun x => radius x.id == k)
  have eq (x : Entry) (h : x ∈ r) := actual_count (List.mem_filter.mp h).1
  have a : r.map (fun x => (allReturns x).card) = r.map (fun x => (hits x.id).length) :=
    List.map_congr_left fun x h => (eq x h).1
  have b : r.map (fun x => (workingReturns x).card) = r.map (fun x => retained x.id) :=
    List.map_congr_left fun x h => (eq x h).2
  have c : r.filter (fun x => (workingReturns x).card != 0) =
      r.filter (fun x => retained x.id != 0) :=
    List.filter_congr fun x h => by rw [(eq x h).2]
  unfold tally breakdown
  dsimp only
  rw [a,b,c]

theorem return_counts : [3,4,6].map tally =
    [(241,3480,3118,241),(16,215,112,16),(5,951,6,3)] := by
  rw [show tally = breakdown from funext tally_correct]
  exact optical_counts

theorem copy_total : (six.map (fun x => (copyReturns x).card)).sum = 939 := by
  have e : six.map (fun x => (copyReturns x).card) = six.map (fun x => (copies x).length) :=
    List.map_congr_left fun _ h => copy_count (List.mem_filter.mp h).1
  rw [e,number_of_copies]

end Diffraction.Atlas
