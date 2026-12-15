import Diffraction.Enumeration.Transport

/-! The simultaneous symmetries used by the atlas, as invertible maps
of the whole lattice. Reflections may interchange the two electrodes. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Enumeration
open Manifest Grid Routing Finset

structure Motion (s : Shape) where
  perm : Equiv.Perm Axis
  flip : Axis → Bool
  fixed : perm 0 = 0
  size : ∀ i, dims s (perm i) = dims s i

namespace Motion
open Atlas (flipAt)
variable {s : Shape} {p q : Point Axis} {A B C D : Routing.Mask Axis}

def act (f : Motion s) (p : Point Axis) (i : Axis) :=
  flipAt (dims s i) (f.flip i) (p (f.perm i))

def inv (f : Motion s) : Motion s where
  perm := f.perm.symm
  flip := fun i => f.flip (f.perm.symm i)
  fixed := f.perm.symm_apply_eq.mpr f.fixed.symm
  size i := by simpa using (f.size (f.perm.symm i)).symm

@[simp] theorem inv_act (f : Motion s) (p : Point Axis) : f.inv.act (f.act p) = p := by
  funext i
  have e := f.inv.size i
  change dims s (f.perm.symm i) = _ at e
  simp only [act,inv,Equiv.apply_symm_apply,e,flipAt]
  split <;> omega

@[simp] theorem act_inv (f : Motion s) (p : Point Axis) : f.act (f.inv.act p) = p := by
  funext i
  simp only [act,inv,Equiv.symm_apply_apply,f.size,flipAt]
  split <;> omega

theorem inj (f : Motion s) : Function.Injective f.act :=
  Function.LeftInverse.injective f.inv_act

theorem box_map (f : Motion s) (hp : p ∈ box (dims s)) : f.act p ∈ box (dims s) := by
  apply mem_box.mpr
  intro i
  have h := mem_box.mp hp (f.perm i)
  rw [f.size] at h
  unfold act flipAt
  split <;> omega

theorem face (f : Motion s) (e : Face p q) : Face (f.act p) (f.act q) := by
  obtain ⟨i,adj,rest⟩ := e
  refine ⟨f.perm.symm i,?_,?_⟩
  · simp only [act,Equiv.apply_symm_apply,flipAt]
    split <;> omega
  · intro j ne
    rw [act,act,rest _ (fun e => ne (f.perm.eq_symm_apply.mpr e))]

theorem corner (f : Motion s) (e : Corner p q) : Corner (f.act p) (f.act q) := by
  refine ⟨f.inj.ne e.1,fun i => ?_⟩
  have := e.2 (f.perm i)
  unfold act flipAt
  split <;> omega

def Carries (f : Motion s) (A C : Routing.Mask Axis) := ∀ p, p ∈ A ↔ f.act p ∈ C

variable {f : Motion s}

theorem Carries.inv (h : f.Carries A C) : f.inv.Carries C A := by
  intro p
  simpa only [act_inv] using (h (f.inv.act p)).symm

theorem Carries.addressed (h : f.Carries A C) (hp : p ∈ A) : f.act p ∈ C :=
  (h p).mp hp

theorem Carries.pull (h : f.Carries A C) (hp : p ∈ C) : f.inv.act p ∈ A :=
  h.inv.addressed hp

theorem Carries.union (a : f.Carries A C) (b : f.Carries B D) : f.Carries (A ∪ B) (C ∪ D) :=
  fun _ => mem_union.trans ((or_congr (a _) (b _)).trans mem_union.symm)

theorem Carries.joint (a : f.Carries A C) (b : f.Carries B D)
    (j : Joint (dims s) A B) : Joint (dims s) C D := by
  intro i
  obtain ⟨⟨p,hp,zero⟩,⟨q,hq,last⟩⟩ := j (f.perm i)
  rw [f.size] at last
  have P := (a.union b).addressed hp
  have Q := (a.union b).addressed hq
  cases e : f.flip i
  · exact ⟨⟨_,P,by simp [act,flipAt,e,zero]⟩,⟨_,Q,by simpa [act,flipAt,e]⟩⟩
  · exact ⟨⟨_,Q,by simp only [act,flipAt,e,↓reduceIte];omega⟩,
      ⟨_,P,by simp only [act,flipAt,e,↓reduceIte];omega⟩⟩

theorem Carries.contacts (a : f.Carries A C) (b : f.Carries B D)
    (h : Match 0 (dims s) A B) : Match 0 (dims s) C D := by
  intro p hp
  rw [a.inv p,b.inv p]
  apply h
  simp only [act,f.inv.fixed,flipAt]
  split <;> omega

/-- Difference vectors transform by a signed permutation, independent of translation. -/
def delta (f : Motion s) (d : Point Axis) (i : Axis) :=
  if f.flip i then -d (f.perm i) else d (f.perm i)

theorem difference (f : Motion s) (p q : Point Axis) :
    f.delta (p-q) = f.act p - f.act q := by
  funext i
  simp only [delta,act,flipAt,Pi.sub_apply]
  split <;> omega

theorem delta_injective (f : Motion s) : Function.Injective f.delta := by
  intro p q e
  funext i
  have h := congrFun e (f.perm.symm i)
  simp only [delta,Equiv.apply_symm_apply] at h
  split at h <;> omega

theorem Carries.histogram (a : f.Carries A C) (d : Point Axis) :
    correlation A d = correlation C (f.delta d) := by
  unfold correlation
  refine card_bij' (fun z _ => (f.act z.1,f.act z.2))
    (fun z _ => (f.inv.act z.1,f.inv.act z.2)) ?_ ?_
    (fun z _ => by simp) (fun z _ => by simp)
  · intro z h
    obtain ⟨hz,rfl⟩ := mem_filter.mp h
    obtain ⟨x,y⟩ := mem_product.mp hz
    exact mem_filter.mpr ⟨mem_product.mpr ⟨a.addressed x,a.addressed y⟩,f.difference _ _⟩
  · intro z h
    obtain ⟨hz,e⟩ := mem_filter.mp h
    obtain ⟨x,y⟩ := mem_product.mp hz
    refine mem_filter.mpr ⟨mem_product.mpr ⟨a.pull x,a.pull y⟩,f.delta_injective ?_⟩
    simpa only [difference,act_inv] using e

theorem Carries.same (a : f.Carries A C) (b : f.Carries B D) (h : Homometric A B) :
    Homometric C D := by
  intro d
  rw [a.inv.histogram,b.inv.histogram,h]

end Motion
end Diffraction.Enumeration

