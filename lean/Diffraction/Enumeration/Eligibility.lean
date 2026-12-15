import Diffraction.Enumeration.Sound

/-! Refine the univariate-axis jobs to their possible integer lengths.
The choices in this refinement also include all multivariate jobs. -/
set_option autoImplicit false
namespace Diffraction.Enumeration.Matrix
open Routing Manifest Grid

def proper (s : Shape) := decide (
  4 ≤ s.width ∨ 4 ≤ s.height ∨ 4 ≤ s.depth ∨
  (1 < s.width ∧ 1 < s.height) ∨ (1 < s.width ∧ 1 < s.depth) ∨
  (1 < s.height ∧ 1 < s.depth))

def choices (s : Shape) : List Shape :=
  (grid (s.width+1) (fun _ => s.height+1) (fun _ _ => s.depth+1)).filter fun v =>
    3 ≤ v.width && 1 ≤ v.height && 1 ≤ v.depth && proper (other s v) && proper v

theorem proper_lengths {u : Index Axis} (long : ∀ i, Along i u → 3 ≤ u i) :
    proper (lengths u) = true := by
  rw [proper,decide_eq_true_eq]
  simp only [lengths]
  rcases thin_or_many u 0 with ⟨i,h⟩ | many
  · have := long i h
    rcases Grid.axes i with rfl | rfl | rfl <;> omega
  · obtain ⟨i,hi,j,hj,ne⟩ := Finset.one_lt_card.mp many
    rw [Finsupp.mem_support_iff] at hi hj
    rcases Grid.axes i with rfl | rfl | rfl <;>
      rcases Grid.axes j with rfl | rfl | rfl <;> first | contradiction | omega

variable {s vbox : Shape} {A B : Routing.Mask Axis} {u v : Index Axis}
  {U V : Poly Axis ℤ} {vs : List Shape}

theorem Instance.selected (h : Instance s A B u v U V) : lengths v ∈ choices s := by
  have e (i : Axis) : u i + v i + 1 = (dims s i).toNat := by
    have t := DFunLike.congr_fun h.signed.split i
    rw [Finsupp.add_apply,cap_apply] at t
    have := h.robust.positive i
    omega
  have h₁ := e 0
  have h₂ := e 1
  have h₃ := e 2
  have width := h.restrictions.width
  rw [choices,List.mem_filter,mem_grid]
  simp only [Bool.and_eq_true,decide_eq_true_eq,other_lengths h.signed.split h.robust.positive]
  refine ⟨?_,⟨⟨⟨?_,?_⟩,?_⟩,proper_lengths (fun _ e => h.restrictions.longU e)⟩,
    proper_lengths (fun _ e => ?_)⟩
  · simp only [lengths,dims,xyz_x,xyz_y,xyz_z,Int.toNat_natCast] at *
    omega
  · simp only [lengths]; omega
  · simp [lengths]
  · simp [lengths]
  · obtain ⟨rfl,t⟩ := h.restrictions.longV e
    exact t

def Jobs (s : Shape) (vs : List Shape) : Prop := ∀ v ∈ vs, Job s v

theorem nil_jobs (s : Shape) : Jobs s [] := by simp [Jobs]

theorem cons_job (job : Job s vbox) (tail : Jobs s vs) : Jobs s (vbox :: vs) := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl | h
  · exact job
  · exact tail v h

def Done (s : Shape) : Prop :=
  ∀ ⦃A B : Routing.Mask Axis⦄, Robust 0 (dims s) A B → Joint (dims s) A B → Listed s A B

theorem complete (e : choices s = vs) (all : Jobs s vs) : Done s := by
  intro A B h tight
  obtain ⟨u,v,U,V,g,-,-,-,-,p,c⟩ := signed_and_parity (h.problem tight)
  have witness : Instance s A B u v U V := ⟨h,g,p,c⟩
  exact all (lengths v) (e ▸ witness.selected) witness rfl

def Cases (ss : List Shape) : Prop := ∀ s ∈ ss, Done s

theorem nil_cases : Cases [] := by simp [Cases]

theorem cons_case (box : Done s) (tail : Cases vs) : Cases (s :: vs) := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | h
  · exact box
  · exact tail t h

end Diffraction.Enumeration.Matrix
