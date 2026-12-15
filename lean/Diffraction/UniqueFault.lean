import Diffraction.ArrayOrders
import Diffraction.Recovery.Angle

/-! Recovering the repeat index from a finite panel. A single tilted
detector will suffice under exact scalar readout. The clean twins share
one label. An edit label records source, repeat and local coordinate. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Twelfth.Copies
open Enumeration.Manifest Enumeration.Grid Recovery Finset AddMonoidAlgebra
open scoped Real

abbrev Patch := Option (Index × Site Axis)

def allowed (S : Finset Index) : Patch → Prop
  | none => True
  | some (r,x) => r ∈ S ∧ x ∈ Routing.box (dims frame)

def signal (S : Finset Index) (b : Bool) : Patch → Recovery.Mask Axis
  | none => pattern S b
  | some (r,x) => toggle (pattern S b) (shift r + x)

def result (b : Bool) : Patch → Option (Bool × Index × Site Axis)
  | none => none
  | some (r,x) => some (b,r,x)

def localCode (b : Bool) : Patch → ℕ
  | none => 0
  | some (_,x) => ticket b x

variable {S : Finset Index} {r s : Index} {x z : Site Axis} {u v : Patch}
variable {b d : Bool}

theorem cover_support (hz : z ∈ (pattern S b).coeff.support) :
    ∃ r ∈ S, ∃ x ∈ Routing.box (dims frame), z = shift r + x := by
  rw [Finsupp.mem_support_iff,pattern,coeff_sum,Finsupp.finsetSum_apply] at hz
  obtain ⟨r,hr,h⟩ := exists_ne_zero_of_sum_ne_zero hz
  rw [coeff_single_mul_apply,one_mul,motif,sites_coeff] at h
  have hm : -shift r + z ∈ pixels frame (side b) := by
    by_contra hn
    exact h (if_neg hn)
  exact ⟨r,hr,_,(mem_pixels.mp hm).1,(add_neg_cancel_left _ _).symm⟩

theorem endpoints (b : Bool) (hr : r ∈ S) :
    shift r + xyz 0 0 0 ∈ (pattern S b).coeff.support ∧
    shift r + xyz 5 0 0 ∈ (pattern S b).coeff.support := by
  have ha : xyz 0 0 0 ∈ pixels frame (side b) := by
    rw [mem_pixels,coords]
    cases b <;> decide
  have hb : xyz 5 0 0 ∈ pixels frame (side b) := by
    rw [mem_pixels,coords]
    cases b <;> decide
  rw [Finsupp.mem_support_iff,Finsupp.mem_support_iff,occupied b hr (mem_pixels.mp ha).1,
    occupied b hr (mem_pixels.mp hb).1,motif,sites_coeff,sites_coeff,if_pos ha,if_pos hb]
  exact ⟨one_ne_zero,one_ne_zero⟩

theorem not_periodic (a : Recovery.Mask Axis) (ha : a.coeff.support.Nonempty)
    (t : Site Axis) (h : ∀ z, a.coeff z = a.coeff (z+t)) : t = 0 := by
  have move (y : Site Axis) (hy : y ∈ a.coeff.support) : y+t ∈ a.coeff.support := by
    rwa [Finsupp.mem_support_iff,← h,← Finsupp.mem_support_iff]
  funext i
  obtain ⟨u,hu,hi⟩ := exists_max_image a.coeff.support (fun v => v i) ha
  obtain ⟨v,hv,lo⟩ := exists_min_image a.coeff.support (fun w => w i) ha
  have p := hi _ (move u hu)
  have q := lo _ (move v hv)
  simp only [Pi.add_apply,Pi.zero_apply] at p q ⊢
  omega

/-- The occupied extreme columns of each copy have residues 0 and 5.
A reflection exchanging the same local site in two copies would have
even centre sum, which cannot reflect both residues into [0,5]. -/
theorem no_reflection (b : Bool) (hr : r ∈ S) (s : Index) (x : Site Axis) :
    ¬ ∀ z, (pattern S b).coeff z =
      (pattern S b).coeff (shift r + x + (shift s + x) - z) := by
  intro h
  have refl (z : Site Axis) (hz : z ∈ (pattern S b).coeff.support) :
      shift r + x + (shift s + x) - z ∈ (pattern S b).coeff.support := by
    rwa [Finsupp.mem_support_iff,← h,← Finsupp.mem_support_iff]
  obtain ⟨p,_,u,hu,eu⟩ := cover_support (refl _ (endpoints b hr).1)
  obtain ⟨q,_,v,hv,ev⟩ := cover_support (refl _ (endpoints b hr).2)
  have e := congrFun eu 0
  have f := congrFun ev 0
  simp only [Pi.add_apply,Pi.sub_apply,shift,xyz_x] at e f
  rw [coords] at hu hv
  simp only [frame,Nat.cast_ofNat] at hu hv
  omega

theorem locate_full (b : Bool) (hr : r ∈ S) (s : Index)
    (hx : x ∈ Routing.box (dims frame))
    (h : ∀ k, power (toggle (pattern S b) (shift r + x)) k =
        power (toggle (pattern S b) (shift s + x)) k) : r = s := by
  rcases theorem2 (binary S b) (binary S b) _ _ (fun _ => rfl) h with a|a
  · have he := not_periodic (pattern S b) ⟨_,(endpoints b hr).1⟩ _ a
    exact disjoint_boxes hx hx (sub_eq_zero.mp he).symm
  exact (no_reflection b hr s x a).elim

theorem code_bound (b : Bool) (h : allowed S u) : localCode b u < 109 := by
  rcases u with _|⟨r,x⟩
  · exact (by decide : 0 < 109)
  change r ∈ S ∧ x ∈ Routing.box (dims frame) at h
  exact (ticket_spec b h.2).1

theorem order_eq (b : Bool) (h : allowed S u) (c : ℕ) :
    power (signal S b u) (frequency c) = rawOrder #S c (localCode b u) := by
  rcases u with _|⟨r,x⟩
  · exact clean_array _ _ _
  change r ∈ S ∧ x ∈ Routing.box (dims frame) at h
  exact single_fault b h.1 h.2 c

theorem same_local (hs : S.Nonempty) (hu : allowed S u) (hv : allowed S v)
    (e : ∀ k, power (signal S b u) k = power (signal S d v) k) :
    localCode b u = localCode d v := by
  have eq (c : ℕ) : scaled #S c (localCode b u) = scaled #S c (localCode d v) := by
    rw [scaled,scaled,← order_eq b hu,← order_eq d hv,e]
  by_contra ne
  have hn : 1 ≤ (#S:ℝ) := by exact_mod_cast card_pos.mpr hs
  have h := (margins hn (code_bound b hu) (code_bound d hv) ne).1
  rw [two,eq,eq 12,sub_self,sub_self,abs_zero,max_self] at h
  exact (not_lt.mpr h) (div_pos gap_pos (by linarith))

theorem unique_full (hs : S.Nonempty) (hu : allowed S u) (hv : allowed S v)
    (e : ∀ k, power (signal S b u) k = power (signal S d v) k) :
    result b u = result d v := by
  have a := congrArg unpack (same_local hs hu hv e)
  rcases u with _|⟨r,x⟩ <;> rcases v with _|⟨s,y⟩
  · rfl
  · change s ∈ S ∧ y ∈ Routing.box (dims frame) at hv
    rw [localCode,localCode,(ticket_spec d hv.2).2.1] at a
    contradiction
  · change r ∈ S ∧ x ∈ Routing.box (dims frame) at hu
    rw [localCode,localCode,(ticket_spec b hu.2).2.1] at a
    contradiction
  change r ∈ S ∧ x ∈ Routing.box (dims frame) at hu
  change s ∈ S ∧ y ∈ Routing.box (dims frame) at hv
  rw [localCode,localCode,(ticket_spec b hu.2).2.1,(ticket_spec d hv.2).2.1] at a
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj a)
  have h := locate_full b hu.1 s hu.2 e
  rw [h]

end Diffraction.Twelfth.Copies
