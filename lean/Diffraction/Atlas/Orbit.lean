import Diffraction.Atlas.Partition
import Diffraction.Atlas.Symmetry
import Diffraction.Atlas.Validation
import Diffraction.Atlas.Sorted

set_option autoImplicit false
noncomputable section
namespace Diffraction.Atlas
open Finset Routing

open Enumeration Enumeration.Manifest Enumeration.Grid


/-! One row per orbit under simultaneous reflections and exchanges of
equal transverse dimensions. The table represents actual coordinates
for every supported shape. -/

variable {s : Shape} {x y : Entry} {a b g : ℕ}

theorem has_shape (h : x ∈ entries) : x.s ∈ shapes :=
  List.contains_iff_mem.mp (List.all_eq_true.mp shape_check _ h)

theorem atlas_else (h : s ∉ shapes) : atlas s = [] := by
  simp only [shapes,List.mem_cons,List.not_mem_nil,or_false,not_or] at h
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩ := h
  simp only [atlas,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,↓reduceIte]

theorem all_sorted (s : Shape) : check s = true := by
  by_cases h : s ∈ shapes
  · exact List.all_eq_true.mp checked_rotations s h
  have e : forShape s = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    obtain ⟨m,e⟩ := List.mem_filter.mp hx
    exact h ((eq_of_beq e) ▸ has_shape m)
  rw [check,ordered,variants,e,atlas_else h]
  rfl

theorem entry_mem (h : x ∈ entries) : x ∈ forShape x.s :=
  List.mem_filter.mpr ⟨h,by simp⟩

theorem base_form (h : x ∈ entries) : oriented x 0 = (x.a,x.b) := by
  obtain hv := all_verified h
  have u := encode_lt hv.robust.insideA
  have v := encode_lt hv.robust.insideB
  rw [hv.codeA] at u
  rw [hv.codeB] at v
  rw [oriented,change_zero _ u,change_zero _ v]

theorem base_present (h : x ∈ entries) : (x.a,x.b) ∈ atlas x.s :=
  (equivalent (all_sorted _)).mpr ⟨x,h,rfl,0,by rw [sym];split <;> decide,base_form h⟩

theorem owner (h : (a,b) ∈ atlas s) :
    ∃! x, x ∈ entries ∧ x.s = s ∧ ∃ g < sym s, oriented x g = (a,b) := by
  obtain ⟨x,hx,rfl,t⟩ := (equivalent (all_sorted _)).mp h
  refine ⟨x,⟨hx,rfl,t⟩,?_⟩
  rintro y ⟨hy,e,u⟩
  have k : y ∈ forShape x.s := List.mem_filter.mpr ⟨hy,by simp [e]⟩
  have xa : (a,b) ∈ forms x := by simpa [forms] using t
  have ya : (a,b) ∈ forms y := by simpa [forms,e] using u
  exact no_overlap (all_sorted _) k (entry_mem hx) ya xa

theorem orbit_size (h : x ∈ entries) :
    ((range (sym x.s)).image (oriented x)).card = x.orbit := by
  have e : (range (sym x.s)).image (oriented x) = (forms x).toFinset := by
    ext p
    simp [forms]
  rw [e,List.toFinset_card_of_nodup (show (forms x).Nodup from List.nodup_dedup _)]
  exact correct_size (all_sorted _) (entry_mem h)

def Presents (s : Shape) (A B : Routing.Mask Axis) (x : Entry) : Prop :=
  x ∈ entries ∧ x.s = s ∧ ∃ g < sym s, ∀ p ∈ box (dims s),
    (p ∈ A ↔ transform s g p ∈ x.A) ∧ (p ∈ B ↔ transform s g p ∈ x.B)

variable {A B : Routing.Mask Axis}

theorem presents_iff (ha : A ⊆ box (dims s)) (hb : B ⊆ box (dims s)) :
    Presents s A B x ↔ x ∈ entries ∧ x.s = s ∧
      ∃ g < sym s, oriented x g = (encode s A,encode s B) := by
  unfold Presents
  refine and_congr_right fun _ => and_congr_right fun e => ?_
  subst s
  refine exists_congr fun k => and_congr_right fun hk => ?_
  have translate {m} {U : Routing.Mask Axis} (hu : U ⊆ box (dims x.s)) :
      (∀ p ∈ box (dims x.s), p ∈ U ↔ transform x.s k p ∈ pixels x.s m) ↔
        change x.s k m = encode x.s U := by
    constructor
    · intro t
      have h : pixels x.s (change x.s k m) = U := by
        ext p
        by_cases u : p ∈ box (dims x.s)
        · rw [change_iff hk u]
          exact (t p u).symm
        exact iff_of_false (fun h => u (inside _ _ h)) (fun h => u (hu h))
      exact pixels_inj marks_small (encode_lt hu) (h.trans (pixels_encode hu).symm)
    intro e p hp
    rw [← change_iff hk hp,e,pixels_encode hu]
  rw [oriented,Prod.mk.injEq,← translate ha,← translate hb]
  exact ⟨fun t => ⟨fun p hp => (t p hp).1,fun p hp => (t p hp).2⟩,
    fun ⟨u,v⟩ p hp => ⟨u p hp,v p hp⟩⟩

theorem unique_representative (ha : A ⊆ box (dims s)) (hb : B ⊆ box (dims s)) :
    (encode s A,encode s B) ∈ atlas s ↔ ∃! x, Presents s A B x := by
  simp_rw [presents_iff ha hb]
  exact ⟨owner,fun h => (equivalent (all_sorted s)).mpr h.exists⟩

end Diffraction.Atlas
