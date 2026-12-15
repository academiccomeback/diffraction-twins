import Diffraction.Recovery.LevelRoot

/-!
# Exact multiplicities of the one-edit detector levels

A histogram entry `(v,c)` means exactly `c` of the one-site toggles
have physical power `v`. We prove equality of the entire lists up to
permutation, so the computation cannot discard an unfavorable site.
-/

set_option autoImplicit false
namespace Diffraction.Recovery.Levels
open Enumeration.Manifest Enumeration.Grid Finset

abbrev Histogram := List (ℕ × ℕ)

def expand (h : Histogram) : List ℕ := h.flatMap fun a => List.replicate a.2 a.1

def phasePair (d : Mode) (s : Shape) (i : ℕ) := d.unit (d.index (voxel s i))

def computed (d : Mode) (s : Shape) (m : ℕ) : Pair :=
  ∑ i ∈ (range s.volume).filter (fun i => m.testBit i = true), phasePair d s i

def level (d : Mode) (s : Shape) (m : ℕ) (p : Pair) (i : ℕ) : ℤ :=
  let u := phasePair d s i
  d.squared (p + (if m.testBit i then -u else u))

noncomputable def editedReadings (d : Mode) (s : Shape) (m : ℕ) :=
  (List.range s.volume).map fun i =>
    power (toggle (sites (pixels s m)) (voxel s i)) d.frequency

/-- In addition to the amplitude and clean power, record the entire
multiset of one-toggle powers on the actual physical sites. -/
structure Exact (d : Mode) (s : Shape) (m : ℕ) (p : Pair) (c : ℕ) (h : Histogram) : Prop where
  amplitude : evaluate d.frequency (sites (pixels s m)) = d.value p
  clean : power (sites (pixels s m)) d.frequency = c
  histogram : (editedReadings d s m).Perm ((expand h).map (fun n : ℕ => (n:ℝ)))

variable {d : Mode} {s : Shape} {m c i : ℕ} {p : Pair} {h : Histogram}

theorem voxel_injective (s : Shape) : Function.Injective (voxel s) := by
  intro i j he
  simpa only [pos_voxel] using congrArg (pos s) he

theorem sum_value (d : Mode) (f : ℕ → Pair) (s : Finset ℕ) :
    ∑ i ∈ s, d.value (f i) = d.value (∑ i ∈ s,f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi,sum_insert hi,ih,d.value_add]

theorem computed_amplitude (d : Mode) (s : Shape) (m : ℕ) :
    evaluate d.frequency (sites (pixels s m)) = d.value (computed d s m) := by
  rw [evaluate_sites,pixels,sum_image (voxel_injective s).injOn]
  simp only [bit_iff,d.phase,computed,phasePair,sum_value]

theorem level_exact (ha : evaluate d.frequency (sites (pixels s m)) = d.value p)
    (hi : i < s.volume) :
    power (toggle (sites (pixels s m)) (voxel s i)) d.frequency = level d s m p i := by
  unfold level
  apply Mode.power_of_value
  rw [toggle,map_add,ha,evaluate_single,d.phase,d.value_add]
  simp only [editSign,sites_coeff,phasePair]
  by_cases hv : m.testBit i = true
  · rw [if_pos ((voxel_pixels hi).mpr hv),if_pos hv,d.value_neg]
    norm_num
  rw [if_neg (mt (voxel_pixels hi).mp hv),if_neg hv]
  norm_num

theorem certify (ha : computed d s m = p) (hc : d.squared p = c)
    (ht : ((List.range s.volume).map (level d s m p)).Perm
      ((expand h).map (fun n : ℕ => (n:ℤ)))) : Exact d s m p c h := by
  have e := (computed_amplitude d s m).trans (congrArg d.value ha)
  refine ⟨e,?_,?_⟩
  · rw [Mode.power_of_value e,hc,Int.cast_natCast]
  have he : editedReadings d s m = ((List.range s.volume).map (level d s m p)).map
      (fun n : ℤ => (n:ℝ)) := by
    rw [editedReadings,List.map_map]
    exact List.map_congr_left fun i hi => level_exact e (List.mem_range.mp hi)
  rw [he]
  simpa only [List.map_map,Function.comp_def,Int.cast_natCast] using
    ht.map (fun n : ℤ => (n:ℝ))

theorem Exact.contains (he : Exact d s m p c h) {x : Site Axis}
    (hx : x ∈ Routing.box (dims s)) :
    ∃ v ∈ expand h, power (toggle (sites (pixels s m)) x) d.frequency = v := by
  have hv : power (toggle (sites (pixels s m)) x) d.frequency ∈ editedReadings d s m :=
    List.mem_map.mpr ⟨pos s x,List.mem_range.mpr (pos_lt hx),by rw [voxel_pos hx]⟩
  obtain ⟨v,hm,hv⟩ := List.mem_map.mp (he.histogram.mem_iff.mp hv)
  exact ⟨v,hm,hv.symm⟩

theorem Exact.realized (he : Exact d s m p c h) {v : ℕ} (hv : v ∈ expand h) :
    ∃ x ∈ Routing.box (dims s), power (toggle (sites (pixels s m)) x) d.frequency = v := by
  have hh := he.histogram.mem_iff.mpr (List.mem_map_of_mem (f := fun n : ℕ => (n:ℝ)) hv)
  obtain ⟨i,hi,hv⟩ := List.mem_map.mp hh
  exact ⟨voxel s i,voxel_mem (List.mem_range.mp hi),hv⟩

theorem mem_expand {v : ℕ} : v ∈ expand h ↔ ∃ q ∈ h, q.2 ≠ 0 ∧ v = q.1 := by
  simp only [expand,List.mem_flatMap,List.mem_replicate]

theorem margin {m' c' L : ℕ} {p' : Pair} {h' : Histogram}
    (ha : Exact d s m p c h) (hb : Exact d s m' p' c' h')
    (hm : ∀ a ∈ h, ∀ b ∈ h', L ≤ (a.1-b.1)+(b.1-a.1))
    {x y : Site Axis} (hx : x ∈ Routing.box (dims s)) (hy : y ∈ Routing.box (dims s)) :
    (L:ℝ) ≤ |power (toggle (sites (pixels s m)) x) d.frequency -
      power (toggle (sites (pixels s m')) y) d.frequency| := by
  obtain ⟨v,hv,hx'⟩ := ha.contains hx
  obtain ⟨u,hu,hy'⟩ := hb.contains hy
  obtain ⟨a,ha,_,rfl⟩ := mem_expand.mp hv
  obtain ⟨b,hb,_,rfl⟩ := mem_expand.mp hu
  rw [hx',hy']
  have he := hm a ha b hb
  rcases le_total a.1 b.1 with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h)),neg_sub]
    exact (le_sub_iff_add_le).mpr (by exact_mod_cast (show L+a.1 ≤ b.1 by omega))
  rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  exact (le_sub_iff_add_le).mpr (by exact_mod_cast (show L+b.1 ≤ a.1 by omega))

end Diffraction.Recovery.Levels

