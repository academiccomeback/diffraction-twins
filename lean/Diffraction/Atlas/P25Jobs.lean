import Diffraction.Atlas.P25Sound

/-! Account for all admissible factor boxes and every branch of a
schedule, including schedules split at different prefix lengths. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Atlas.P25
open Routing Enumeration Enumeration.Manifest Enumeration.Grid Enumeration.Matrix

variable {x : Entry} {k n j : ℕ} {p : Plan} {vbox : Shape}
  {A B : Routing.Mask Axis} {u v : Index Axis} {U V : Poly Axis ℤ}

def Branch (x : Entry) (k : ℕ) (vbox : Shape) (p : Plan) (n j : ℕ) : Prop :=
  ∀ ⦃A B u v U V⦄, Instance x k A B u v U V → lengths v = vbox →
    keyBits (bits u v U V) (prefixKeys p n) = j → (encode x.s A,encode x.s B) ∈ extra x

theorem checked (e : inspect x k vbox p n j = true) : Branch x k vbox p n j := by
  intro A B u v U V h eq seedEq
  subst vbox j
  rw [inspect,other_lengths h.signed.split h.positive] at e
  exact h.resolve (h.scan ⟨_,root_row _ _⟩ _ _) e

theorem split (bound : n < (p.steps.flatMap Step.keys).length)
    (left : Branch x k vbox p (n+1) (2*j)) (right : Branch x k vbox p (n+1) (2*j+1)) :
    Branch x k vbox p n j := by
  intro A B u v U V h boxEq seedEq
  have eq : prefixKeys p (n+1) = (p.steps.flatMap Step.keys)[n] :: prefixKeys p n := by
    rw [prefixKeys,List.take_succ_eq_append_getElem bound,List.reverse_append,List.reverse_singleton]
    rfl
  cases b : bits u v U V (p.steps.flatMap Step.keys)[n] with
  | false => exact left h boxEq (by rw [eq,keyBits,b,seedEq]; simp)
  | true => exact right h boxEq (by rw [eq,keyBits,b,seedEq]; simp [Nat.add_comm])

def Job (x : Entry) (k : ℕ) (vbox : Shape) : Prop :=
  ∀ ⦃A B u v U V⦄, Instance x k A B u v U V → lengths v = vbox → (encode x.s A,encode x.s B) ∈ extra x

theorem root_branch (h : Branch x k vbox p 0 0) : Job x k vbox :=
  fun _ _ _ _ _ _ d e => h d e (by simp [prefixKeys,keyBits])

def boxes (s : Shape) : List Shape :=
  (grid (s.width+1) (fun _ => s.height+1) (fun _ _ => s.depth+1)).filter fun v =>
    3 ≤ v.width && 1 ≤ v.height && 1 ≤ v.depth

theorem Instance.selected (h : Instance x k A B u v U V) : lengths v ∈ boxes x.s := by
  have e (i : Axis) : u i + v i + 1 = (dims x.s i).toNat := by
    have t := DFunLike.congr_fun h.signed.split i
    rw [Finsupp.add_apply,cap_apply] at t
    have := h.positive i
    omega
  have h₁ := e 0
  have h₂ := e 1
  have h₃ := e 2
  have width := h.wide
  rw [boxes,List.mem_filter,mem_grid]
  simp only [Bool.and_eq_true,lengths,dims,xyz_x,xyz_y,xyz_z,
    Int.toNat_natCast] at h₁ h₂ h₃ ⊢
  exact ⟨by omega,⟨decide_eq_true (by omega),decide_eq_true (by omega)⟩,decide_eq_true (by omega)⟩

def Jobs (x : Entry) (k : ℕ) (vs : List Shape) : Prop := ∀ v ∈ vs, Job x k v

theorem done (x : Entry) (k : ℕ) : Jobs x k [] := by simp [Jobs]

theorem cons {vs : List Shape} (h : Job x k vbox) (tail : Jobs x k vs) :
    Jobs x k (vbox :: vs) := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl | q
  · exact h
  · exact tail v q

theorem complete {vs : List Shape} (e : boxes x.s = vs) (all : Jobs x k vs) :
    ∀ ⦃A B⦄, Hard x k A B → (encode x.s A,encode x.s B) ∈ extra x := by
  intro A B h
  obtain ⟨u,v,U,V,g⟩ := frame h
  exact all (lengths v) (e ▸ g.selected) g rfl

def ex82 : Entry :=
  ⟨82,⟨6,4,3⟩,1089763051705399831630,2106892046736151398620,252201608123780096,
    69793218560,34,30,16,219,2,0,true,false,4⟩
def ex146 : Entry :=
  ⟨146,⟨6,6,2⟩,474344846137361755214,917066704318939121884,3201777860144128,
    2306405959167115264,34,35,14,257,2,1,true,false,8⟩

set_option maxRecDepth 4000 in
theorem eq82 (hx : x ∈ entries) (i : x.id = 82) : x = ex82 := by
  have sel : entries.filter (fun y => y.id == 82) = [ex82] := by decide +kernel
  exact List.mem_singleton.mp (sel ▸ List.mem_filter.mpr ⟨hx,beq_iff_eq.mpr i⟩)

set_option maxRecDepth 4000 in
theorem eq146 (hx : x ∈ entries) (i : x.id = 146) : x = ex146 := by
  have sel : entries.filter (fun y => y.id == 146) = [ex146] := by decide +kernel
  exact List.mem_singleton.mp (sel ▸ List.mem_filter.mpr ⟨hx,beq_iff_eq.mpr i⟩)

theorem graph82 : graphs ex82.s = true := by decide +kernel
theorem graph146 : graphs ex146.s = true := by decide +kernel

end Diffraction.Atlas.P25
