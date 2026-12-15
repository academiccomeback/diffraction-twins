import Diffraction.Family.SmallBox
import Diffraction.Enumeration.Sound

/-! The small planar search. Partial rows and columns are read
optimistically. Only a necessary solid line, necessary empty column,
and selected autocorrelation tests are used to eliminate assignments. -/
set_option autoImplicit false
namespace Diffraction.Family.Small
open Routing Enumeration Enumeration.Manifest Enumeration.Grid Enumeration.Matrix

def lines (w h active : ℕ) (a : Image) :=
  unionBits ((List.range h).map fun y =>
    interBits active ((List.range w).map fun x => readOr a (x+w*y) active))

def holes (w h active : ℕ) (b : Image) :=
  unionBits ((List.range w).map fun x =>
    interBits active ((List.range h).map fun y => active ^^^ readOr b (x+w*y) 0))

def sift (w h : ℕ) (u v : Shape) (t : Polys) (st : Step) (f : Table) :=
  let a := draw f u v false t
  let b := draw f u v true t
  let keepers := lines w h f.live a &&& holes w h f.live b
  let g := drop (keep f keepers) (Matrix.lags (plane w h) u v a b st.bits st.checks)
  if st.flags.testBit 2 then compact g else g

def scan (w h : ℕ) (u v : Shape) (t : Polys) : List Step → Table → Table
  | [],f => f
  | st :: tail,f =>
    if f.live == 0 then f else
    scan w h u v t tail (sift w h u v t st (expand f st.keys))

def inspect (w h : ℕ) (v : Shape) (p : List Step) :=
  let s := plane w h
  let u := other s v
  let t := polynomials s u v
  let f := scan w h u v t p (root [] 0)
  f.live == 0

noncomputable section
variable {w h i j r : ℕ} {A B : Routing.Mask Axis} {u v : Index Axis}
  {U V : Poly Axis ℤ} {f : Table} {a b : Image}

private theorem cell (hi : i < w) (hj : j < h) :
    i+w*j < (plane w h).volume ∧ voxel (plane w h) (i+w*j) = xyz i j 0 := by
  have m : xyz i j 0 ∈ box (dims (plane w h)) := by
    rw [Grid.coords]
    simp [plane,hi,hj]
  have e : pos (plane w h) (xyz i j 0) = i+w*j := by simp [pos,plane]
  rw [← e]
  exact ⟨pos_lt m,voxel_pos m⟩

theorem Solid.lines (hA : Solid w h A) (ha : Shows (plane w h) r a A)
    (active : f.live.testBit r = true) : (Small.lines w h f.live a).testBit r = true := by
  obtain ⟨y,hy,full⟩ := hA
  rw [Small.lines,unionBits_bit]
  refine ⟨_,List.mem_map.mpr ⟨y,List.mem_range.mpr hy,rfl⟩,(interBits_bit _ _ _).mpr
    ⟨active,?_⟩⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
  have p := cell (List.mem_range.mp hx) hy
  unfold readOr
  cases q : peek a (x + w*y) with
  | none => exact active
  | some c => exact (ha p.1 q).mpr (by rw [p.2]; exact full x (List.mem_range.mp hx))

theorem Hollow.holes (hB : Hollow w B) (hb : Shows (plane w h) r b B)
    (active : f.live.testBit r = true) : (Small.holes w h f.live b).testBit r = true := by
  obtain ⟨x,hx,blank⟩ := hB
  rw [Small.holes,unionBits_bit]
  refine ⟨_,List.mem_map.mpr ⟨x,List.mem_range.mpr hx,rfl⟩,(interBits_bit _ _ _).mpr
    ⟨active,?_⟩⟩
  intro z hz
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
  have p := cell hx (List.mem_range.mp hy)
  unfold readOr
  cases q : peek b (x + w*y) with
  | none => simp [active]
  | some c =>
    have no : c.testBit r = false := by
      apply Bool.eq_false_iff.mpr
      intro e
      exact blank _ ((hb p.1 q).mp e) (by rw [p.2]; rfl)
    simp [active,no]

theorem Instance.lags (d : Instance w h A B u v U V)
    (ha : Shows (plane w h) r a A) (hb : Shows (plane w h) r b B) (k : ℕ) (checks : List ℕ) :
    (Matrix.lags (plane w h) (lengths u) (lengths v) a b k checks).testBit r = false := by
  have vol : 0 < (plane w h).volume :=
    Nat.mul_pos (Nat.mul_pos d.problem.width d.problem.height) Nat.zero_lt_one
  apply Bool.eq_false_iff.mpr
  rw [ne_eq,Matrix.lags,unionBits_bit]
  rintro ⟨y,hy,yes⟩
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hy
  have hi := Nat.mod_lt t vol
  have hj := Nat.mod_lt (t/(plane w h).volume) vol
  apply Bool.eq_false_iff.mp _ yes
  unfold Matrix.lag
  dsimp only
  have p := d.problem
  split
  · exact window_pass ha hb.direct hi hj
      (fun w => w.equal p.first p.second d.signed (no_clips _)) _
  split
  · exact window_pass ha hb.direct hi hj
      (fun w => w.equal p.first p.second d.signed (clips_flat _)) _
  · exact window_pass ha hb.invert hi hj
      (fun w => w.rotated p.first p.second d.signed (clips_flat _)) _

theorem Instance.sift (d : Instance w h A B u v U V) (repr : Represents f (bits u v U V))
    (st : Step) :
    Represents (Small.sift w h (lengths u) (lengths v)
      (polynomials (plane w h) (lengths u) (lengths v)) st f) (bits u v U V) := by
  obtain ⟨i,row⟩ := repr
  have p := d.problem
  let t := polynomials (plane w h) (lengths u) (lengths v)
  let a := draw f (lengths u) (lengths v) false t
  let b := draw f (lengths u) (lengths v) true t
  obtain ⟨ha,hb⟩ : Shows (plane w h) i a A ∧ Shows (plane w h) i b B :=
    d.inputs.draw_pair row p.first p.second d.binary
  let keepers := lines w h f.live a &&& holes w h f.live b
  let g := drop (keep f keepers)
    (Matrix.lags (plane w h) (lengths u) (lengths v) a b st.bits st.checks)
  have e : keepers.testBit i = true := by
    rw [show keepers = _ from rfl,Nat.testBit_and,Bool.and_eq_true]
    exact ⟨p.solid.lines ha row.live,p.hollow.holes hb row.live⟩
  have pass : Represents g (bits u v U V) :=
    ⟨i,(row.keep e).drop (d.lags ha hb _ _)⟩
  change Represents (if st.flags.testBit 2 then compact g else g) _
  split
  · exact pass.compact
  · exact pass

theorem Instance.scan (d : Instance w h A B u v U V) (repr : Represents f (bits u v U V))
    (st : List Step) :
    Represents (Small.scan w h (lengths u) (lengths v)
      (polynomials (plane w h) (lengths u) (lengths v)) st f) (bits u v U V) := by
  induction st generalizing f with
  | nil => exact repr
  | cons t ts ih =>
    rw [Small.scan]
    split
    · exact repr
    · exact ih (d.sift (repr.expand _) _)

def Job (w h : ℕ) (vbox : Shape) : Prop :=
  ∀ ⦃A B u v U V⦄, Instance w h A B u v U V → lengths v = vbox → False

theorem checked {vbox : Shape} (p : List Step) (e : inspect w h vbox p = true) : Job w h vbox := by
  intro A B u v U V d eq
  subst vbox
  rw [inspect,other_lengths d.signed.split d.problem.positive,beq_iff_eq] at e
  obtain ⟨i,row⟩ := d.scan ⟨_,root_row _ []⟩ p
  have bad := row.live
  change (Small.scan w h (lengths u) (lengths v)
    (polynomials (plane w h) (lengths u) (lengths v)) p (root [] 0)).live.testBit i = true at bad
  rw [e,Nat.zero_testBit] at bad
  contradiction

abbrev Task := ℕ × ℕ × Shape

def tasks : List Task :=
  (List.range 10).flatMap fun w => (List.range 10).flatMap fun h =>
    if 4 ≤ w ∧ 4 ≤ h ∧ w*h ≤ 36 then
      ((grid w (fun _ => h) (fun _ _ => 2)).filter fun v =>
        3 ≤ v.width && 2 ≤ v.height && v.depth == 1).map fun v => (w,h,v)
    else []

theorem Instance.appears (d : Instance w h A B u v U V) (tall : 4 ≤ h) (area : w*h ≤ 36) :
    (w,h,lengths v) ∈ tasks := by
  obtain ⟨wide,_,low,high,y,z,dep⟩ := d.sizes
  have small : w < 10 ∧ h < 10 := by constructor <;> nlinarith
  rw [tasks]
  refine List.mem_flatMap.mpr ⟨_,List.mem_range.mpr small.1,
    List.mem_flatMap.mpr ⟨_,List.mem_range.mpr small.2,?_⟩⟩
  rw [if_pos ⟨wide,tall,area⟩]
  refine List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨?_,?_⟩,rfl⟩
  · rw [mem_grid]
    exact ⟨high,z,by omega⟩
  · exact (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr
      ⟨decide_eq_true low,decide_eq_true y⟩,beq_iff_eq.mpr dep⟩

def Verified (ts : List Task) : Prop := ∀ t ∈ ts, Job t.1 t.2.1 t.2.2

theorem nil_tasks : Verified [] := by simp [Verified]

theorem cons_task {ts : List Task} {vbox : Shape} (task : Job w h vbox) (other : Verified ts) :
    Verified ((w,h,vbox) :: ts) := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | h
  · exact task
  · exact other _ h

theorem trim {ts : List Task} (all : Verified ts) (e : tasks = ts)
    (d : Situation w h A B) (area : w*h ≤ 36) : h = 3 ∧ w ≤ 12 := by
  obtain ⟨u,v,U,V,f⟩ := d.frame
  have e₃ : h = 3 := by
    have low := f.sizes.2.1
    by_contra! ne
    exact all _ (e ▸ f.appears (by omega) area) f rfl
  exact ⟨e₃,by rw [e₃] at area; omega⟩

end
end Diffraction.Family.Small
