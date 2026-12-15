import Diffraction.Enumeration.Presentations

/-! The atlas codes realize exactly the simultaneous axis reflections and
axis permutations that fix the horizontal axis and preserve shape. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Enumeration
open Manifest Grid Routing

namespace Motion
variable {s : Shape}

def identity (s : Shape) : Motion s := ⟨Equiv.refl _,fun _ => false,rfl,fun _ => rfl⟩

def comp (g f : Motion s) : Motion s where
  perm := g.perm.trans f.perm
  flip i := (g.flip i).xor (f.flip (g.perm i))
  fixed := by simp [f.fixed,g.fixed]
  size i := by simp [f.size,g.size]

@[simp] theorem act_comp (g f : Motion s) (p : Point Axis) :
    (g.comp f).act p = g.act (f.act p) := by
  funext i
  simp only [act,comp,Equiv.trans_apply,g.size,Atlas.flipAt]
  by_cases h : g.flip i = true <;> by_cases k : f.flip (g.perm i) = true <;> simp [h,k]

theorem codes (f : Motion s) : ∃ g < Atlas.sym s, f.act = Atlas.transform s g := by
  have distinct {i j : Axis} (h : i ≠ j) : f.perm i ≠ f.perm j := f.perm.injective.ne h
  have first : f.perm 1 = 1 ∨ f.perm 1 = 2 :=
    (Grid.axes _).resolve_left (by rw [← f.fixed];exact distinct (by decide))
  have last : f.perm 2 = 1 ∨ f.perm 2 = 2 :=
    (Grid.axes _).resolve_left (by rw [← f.fixed];exact distinct (by decide))
  rcases first with one|one
  · have two := last.resolve_left (fun e => distinct (by decide : (2:Axis) ≠ 1) (e.trans one.symm))
    obtain ⟨hg,hx,hy,hz,ht⟩ := Atlas.flags_ok s (f.flip 0) (f.flip 1) (f.flip 2) false
      (fun h => by contradiction)
    refine ⟨_,hg,?_⟩
    funext p i
    rcases Grid.axes i with rfl|rfl|rfl <;>
      simp [act,f.fixed,one,two,Atlas.transform,hx,hy,hz,ht,dims]
  · have two := last.resolve_right (fun e => distinct (by decide : (2:Axis) ≠ 1) (e.trans one.symm))
    have same : s.height = s.depth := by
      have := f.size 1
      rw [one] at this
      exact Int.ofNat_inj.mp this.symm
    obtain ⟨hg,hx,hy,hz,ht⟩ := Atlas.flags_ok s (f.flip 0) (f.flip 2) (f.flip 1) true
      (fun _ => same)
    refine ⟨_,hg,?_⟩
    funext p i
    rcases Grid.axes i with rfl|rfl|rfl <;>
      simp [act,f.fixed,one,two,Atlas.transform,hx,hy,hz,ht,dims,same]

end Motion

namespace Survey

structure Pair where
  s : Shape
  A : Routing.Mask Axis
  B : Routing.Mask Axis
  deriving DecidableEq

def Valid (n : ℕ) (u : Pair) : Prop :=
  u.s.volume = n ∧ u.s.depth ≤ u.s.height ∧
  (u.s.volume ≤ if u.s.depth = 1 then 55 else 72) ∧
  Robust 0 (dims u.s) u.A u.B ∧ Joint (dims u.s) u.A u.B

def Equivalent (u v : Pair) : Prop :=
  u.s = v.s ∧ ∃ f : Motion u.s, f.Carries u.A v.A ∧ f.Carries u.B v.B

def base (x : Atlas.Entry) : Pair := ⟨x.s,x.A,x.B⟩

variable {u v w : Pair} {x : Atlas.Entry}

theorem Equivalent.refl (u : Pair) : Equivalent u u :=
  ⟨rfl,Motion.identity _,fun _ => Iff.rfl,fun _ => Iff.rfl⟩

theorem Equivalent.symm (h : Equivalent u v) : Equivalent v u := by
  obtain ⟨s,A,B⟩ := u
  obtain ⟨t,C,D⟩ := v
  obtain ⟨e,f,a,b⟩ := h
  change s = t at e
  subst t
  exact ⟨rfl,f.inv,a.inv,b.inv⟩

theorem Equivalent.trans (h : Equivalent u v) (k : Equivalent v w) : Equivalent u w := by
  obtain ⟨s,A,B⟩ := u
  obtain ⟨t,C,D⟩ := v
  obtain ⟨e,f,a,b⟩ := h
  change s = t at e
  subst t
  obtain ⟨eq,g,c,d⟩ := k
  refine ⟨eq,g.comp f,fun p => ?_,fun p => ?_⟩
  · rw [Motion.act_comp,← c _,← a _]
  · rw [Motion.act_comp,← d _,← b _]

theorem symmetry (hx : x ∈ Atlas.entries)
    (ha : u.A ⊆ box (dims u.s)) (hb : u.B ⊆ box (dims u.s)) :
    Atlas.Presents u.s u.A u.B x ↔ Equivalent u (base x) := by
  refine ⟨fun h => ⟨h.2.1.symm,Motion.presentation h ha hb⟩,?_⟩
  rintro ⟨eq,f,a,b⟩
  obtain ⟨g,hg,code⟩ := f.codes
  refine ⟨hx,eq.symm,g,hg,fun p _ => ?_⟩
  rw [← code]
  exact ⟨a p,b p⟩

end Survey
end Diffraction.Enumeration

