import Diffraction.Enumeration.Record

/-! Interpretation of the recorded masks and their cross-checks.
The class relation uses the actual oriented coordinates of the masks.
It does not make use of the class labels in the records. The proofs
validate those labels from the coordinates. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Enumeration.Records
open Manifest Grid Routing
open Atlas (Entry Presents)

variable {s : Shape} {z : Hit} {r q : Run} {t : Row} {x : Entry}

def Hit.belongs (s : Shape) (z : Hit) (x : Entry) : Prop :=
  Presents s (pixels s z.a) (pixels s z.b) x

def Run.reports (r : Run) (x : Entry) : Prop :=
  ∃ z ∈ r.hits, z.belongs r.key.s x

structure Witness (s : Shape) (z : Hit) : Prop where
  lo : 1 ≤ z.id
  hi : z.id ≤ 262
  correct : z.belongs s (Atlas.get z.id)
  unique : ∀ x, z.belongs s x → x = Atlas.get z.id
  properties : Orientation s (pixels s z.a) (pixels s z.b) (Atlas.get z.id)
  sitesA : (pixels s z.a).card = z.sites
  sitesB : (pixels s z.b).card = z.sites

theorem Hit.sound (h : z.valid s = true) : Witness s z := by
  simp only [Hit.valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨lo,hi,shape,pop,lim⟩,eq⟩ := h
  have bits : (Atlas.oriented (Atlas.get z.id) z.g).1 < 2^(Atlas.get z.id).s.volume ∧
      (Atlas.oriented (Atlas.get z.id) z.g).2 < 2^(Atlas.get z.id).s.volume :=
    ⟨Atlas.marks_small,Atlas.marks_small⟩
  rw [shape,eq] at bits
  have ha := inside s z.a
  have hb := inside s z.b
  have e : Presents s (pixels s z.a) (pixels s z.b) (Atlas.get z.id) :=
    (Atlas.presents_iff ha hb).mpr ⟨Atlas.get_mem _ hi,shape,z.g,lim,by
      rw [encode_pixels bits.1,encode_pixels bits.2,eq]⟩
  have owner := (Atlas.unique_representative ha hb).mp
    ((Atlas.equivalent (Atlas.all_sorted s)).mpr ⟨_,(Atlas.presents_iff ha hb).mp e⟩)
  have v := orientation e ha hb
  exact ⟨lo,hi,e,fun _ hx => owner.unique hx e,v,
    v.populationA.trans pop.symm,v.populationB.trans pop.symm⟩

theorem codes_iff (l : List Hit) (i : ℕ) :
    (codes l).testBit i = true ↔ ∃ z ∈ l, z.id = i := by
  induction l with
  | nil => simp [codes]
  | cons a l ih =>
    rw [codes,Nat.testBit_or,Bool.or_eq_true,ih,Atlas.test_bit]
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]

def Run.Sound (r : Run) : Prop := ∀ z ∈ r.hits, Witness r.key.s z

theorem Run.sound (h : r.valid = true) : r.Sound :=
  fun z hz => Hit.sound (List.all_eq_true.mp h z hz)

theorem Run.Sound.reports_iff (h : r.Sound) (x : Entry) :
    r.reports x ↔ x ∈ Atlas.entries ∧ (codes r.hits).testBit x.id = true := by
  rw [codes_iff]
  constructor
  · rintro ⟨z,hz,e⟩
    have w := h z hz
    exact ⟨e.1,z,hz,by rw [w.unique x e,Atlas.id_at _ w.lo w.hi]⟩
  rintro ⟨hx,z,hz,eq⟩
  have w := h z hz
  exact ⟨z,hz,by rw [Atlas.of_id hx eq.symm w.lo w.hi];exact w.correct⟩

structure Match (r q : Run) : Prop where
  key : r.key = q.key
  sound : q.Sound
  classes : ∀ x, r.reports x ↔ q.reports x

theorem Run.matches (h : r.Sound) (ok : r.compares q = true) : Match r q := by
  simp only [Run.compares,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨key,eq⟩,v⟩ := ok
  have hq := Run.sound v
  refine ⟨key,hq,fun x => ?_⟩
  rw [h.reports_iff,hq.reports_iff,eq]

structure Agrees (t : Row) : Prop where
  sound : t.main.Sound
  independent : Match t.main t.independent
  control : ∀ q, t.control = some q → Match t.main q

theorem Row.agrees (h : t.check = true) : Agrees t := by
  rw [Row.check,Bool.and_eq_true,Bool.and_eq_true] at h
  obtain ⟨⟨v,eq⟩,ctrl⟩ := h
  have hv := Run.sound v
  refine ⟨hv,Run.matches hv eq,fun q hq => Run.matches hv ?_⟩
  rw [hq] at ctrl
  exact ctrl

def pool : List Row → ℕ
  | [] => 0
  | t :: ts => codes t.main.hits ||| pool ts

theorem pool_iff (ts : List Row) (h : ∀ t ∈ ts, Agrees t) (x : Entry) (hx : x ∈ Atlas.entries) :
    (pool ts).testBit x.id = true ↔ ∃ t ∈ ts, t.main.reports x := by
  induction ts with
  | nil => simp [pool]
  | cons a ts ih =>
    have hv := (h a (List.mem_cons_self)).sound
    have q := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    rw [pool,Nat.testBit_or,Bool.or_eq_true,q]
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left,hv.reports_iff,hx,true_and]

theorem jobs_unique (s : Shape) : (jobs s).Nodup := by
  rw [jobs,List.nodup_append]
  refine ⟨(axes_nodup s).map ?_,(factors_nodup s).map ?_,?_⟩
  · intro i j h
    exact Fin.ext (Key.mk.inj h).2.1
  · intro v w h
    exact (Key.mk.inj h).2.2
  · intro k hk k' hk' he
    subst k'
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hk
    obtain ⟨v,_,e⟩ := List.mem_map.mp hk'
    exact (Nat.ne_of_lt i.isLt) (Key.mk.inj e).2.1.symm

theorem jobs_shape {k : Key} (h : k ∈ jobs s) : k.s = s := by
  rcases List.mem_append.mp h with h|h <;>
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h <;> rfl

theorem manifest_unique (b : Bool) (l u : ℕ) : ((boxes b l u).flatMap jobs).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun s _ => jobs_unique s,(boxes_nodup b l u).pairwise_of_forall_ne ?_⟩
  intro a _ b _ ne
  exact List.disjoint_left.mpr (fun _ ha hb => ne ((jobs_shape ha).symm.trans (jobs_shape hb)))

theorem matched {ts : List Row} {b : Bool} {l u : ℕ}
    (check : ∀ t ∈ ts, Agrees t)
    (keys : ts.map (fun t => t.main.key) = (boxes b l u).flatMap jobs)
    (hs : s ∈ boxes b l u) {k : Key} (hk : k ∈ jobs s) :
    ∃! t, t ∈ ts ∧ t.main.key = k ∧ Agrees t := by
  have mem : k ∈ ts.map (fun t => t.main.key) := by
    rw [keys]
    exact List.mem_flatMap.mpr ⟨s,hs,hk⟩
  obtain ⟨a,ha,e⟩ := List.mem_map.mp mem
  refine ⟨a,⟨ha,e,check a ha⟩,fun t ht => ?_⟩
  have nd := manifest_unique b l u
  rw [← keys] at nd
  exact List.inj_on_of_nodup_map nd ht.1 ha (ht.2.1.trans e.symm)

end Diffraction.Enumeration.Records
