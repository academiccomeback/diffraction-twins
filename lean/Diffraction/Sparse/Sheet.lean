import Diffraction.Sparse.Reduction
import Diffraction.Returns.Classification

set_option autoImplicit false
noncomputable section
namespace Diffraction.Sparse
open Atlas Optics
open Finset Routing

open Enumeration Enumeration.Manifest Enumeration.Grid


/-! Row one has already been classified by the radius-four decoding
theorem. Here we convert its coordinates and mask edits exactly. -/

def planar : Shape := ⟨6,9,1⟩
def linear (p : Point Axis) := 6 * (p 0 + 11 * p 1)
def lit (a : ℕ) := (range 54).filter fun i => a.testBit i = true
def word (f : Bool) := if f then pb else pa
def altered (f : Bool) (a : ℕ) := changes 54 (word f) a
def codeOf (S : Returns.Pattern) := marks 54 fun i => decide (i ∈ S)

variable {m : ℕ} {A B : Routing.Mask Axis} {f : Bool} {p : Point Axis}

theorem coordinates (h : p ∈ box (dims planar)) :
    linear p = (6 * (Returns.lagIndex (pos planar p)) : ℕ) ∧
    0 ≤ linear p ∧ linear p ≤ 558 := by
  have hc := coords.mp h
  simp only [linear,Returns.lagIndex,pos,planar] at *
  omega

theorem reading_sheet (a : ℕ) :
    Sparse.eval linear 558 (pixels planar a) =
      Returns.forward (lit a) * Returns.backward (lit a) := by
  rw [eval,Returns.forward,Returns.backward]
  congr 1
  · calc
      _ = ∑ p ∈ pixels planar a, 2^(Returns.low (pos planar p)) := by
        refine sum_congr rfl fun p hp => ?_
        rw [(coordinates (inside _ _ hp)).1,Int.toNat_natCast,Returns.low]
      _ = _ := by
        rw [mask_eval planar a (fun i => 2^Returns.low i),lit,sum_filter];rfl
  calc
    _ = ∑ p ∈ pixels planar a, 2^(6*(93-Returns.lagIndex (pos planar p))) := by
      refine sum_congr rfl fun p hp => ?_
      have v := coordinates (inside _ _ hp)
      congr 1
      omega
    _ = _ := by
      rw [mask_eval planar a (fun i => 2^(6*(93-Returns.lagIndex i))),lit,sum_filter];rfl

theorem direct_key (u : A ⊆ box (dims planar)) (v : B ⊆ box (dims planar))
    (eq : Homometric A B) :
    Returns.key (lit (encode planar A)) = Returns.key (lit (encode planar B)) := by
  have lin : ∀ p q, linear (p-q) = linear p - linear q := by
    intro p q
    simp only [linear,Pi.sub_apply]
    ring
  unfold Returns.key
  rw [← reading_sheet,← reading_sheet,pixels_encode u,pixels_encode v,
    eval_lags (c:=558) lin (fun _ h => (coordinates (u h)).2),
    eval_lags (c:=558) lin (fun _ h => (coordinates (v h)).2),hom_iff_lags.mp eq]

theorem paint (f : Bool) (m : ℕ) : Returns.paint f (altered f m) = lit m := by
  ext i
  rw [Returns.paint,Returns.change_mem]
  simp only [Returns.initial,lit,mem_filter,mem_range,altered,chosen,word]
  by_cases h : i < 54 <;> cases (if f then pb else pa).testBit i <;> cases m.testBit i <;> simp [h]

theorem restore (h : m < 2^54) (f : Bool) :
    codeOf (Returns.paint f (altered f m)) = m := by
  rw [paint]
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  simp only [codeOf,marks_iff,decide_eq_true_eq,lit,mem_filter,mem_range]
  exact ⟨fun p => p.2.2,fun e => ⟨small h e,small h e,e⟩⟩

theorem legal (f : Bool) (u : A ⊆ box (dims planar))
    (d : distance (pixels planar (word f)) A ≤ 4) :
    (f,altered f (encode planar A)) ∈ Returns.labels 4 := by
  apply Returns.label_iff.mpr
  refine ⟨fun _ t => (chosen.mp t).1,?_⟩
  rw [← pixels_encode u,distance_eq] at d
  change (changes 54 _ _).card ≤ 4
  rw [amount]
  exact d

end Diffraction.Sparse
