import Diffraction.Enumeration.LineJobs

/-! The two-layer tests used for the large depth-two jobs. The two
planes are compared in the same order if V is flat, in opposite order
if U is flat. The lag at depth one has a separate Laurent hash check. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Enumeration
open Finset Routing
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {x i : ι} {w : Point ι}
  {A B : Routing.Mask ι} {u v : Index ι} {U V : Poly ι ℤ}

def plane (i : ι) (k : ℤ) (A : Routing.Mask ι) := A.filter (fun p => p i = k)

theorem plane_section (ha : A ⊆ box w) (i : ι) (k : ℕ) :
    plane i k A = A.filter (fun p => On {i} (Finsupp.single i k) (index p)) := by
  apply filter_congr
  intro p hp
  have := mem_box.mp (ha hp) i
  simp [On]
  omega

omit [DecidableEq ι] in
theorem plane_other (B : Routing.Mask ι) (w : Point ι) (i : ι) (k : ℤ) :
    plane i k (inverted w B) = inverted w (plane i (w i-1-k) B) := by
  ext p
  simp only [plane,inverted,mem_filter,mem_image]
  constructor
  · rintro ⟨⟨q,hq,rfl⟩,e⟩
    exact ⟨q,⟨hq,by unfold mirror at e;omega⟩,rfl⟩
  rintro ⟨q,⟨hq,e⟩,rfl⟩
  exact ⟨⟨q,hq,rfl⟩,by unfold mirror;omega⟩

theorem inversion_lags (hb : B ⊆ box w) : Homometric (inverted w B) B := by
  apply homometric_of_product (inverted_inside hb) hb
  rw [code_inverted _ hb,rev_rev (fits_code _ hb),mul_comm]

theorem Grouped.plane_lags (ha : A ⊆ box w) (hb : B ⊆ box w)
    (g : Grouped (cap w) {i} (code ℤ A) (code ℤ B)) (j : ℕ) :
    Homometric (plane i j A) (plane i j B) := by
  rw [plane_section ha,plane_section hb]
  exact g.homometric ha hb _

theorem Problem.plane_jobs (h : Problem x w A B)
    (f : Factors (cap w) (code ℤ A) (code ℤ B) u v U V) (two : w i = 2) :
    (v i = 0 ∧ ∀ j : ℕ, j < 2 → Homometric (plane i j A) (plane i j B)) ∨
    (u i = 0 ∧ ∀ j : ℕ, j < 2 → Homometric (plane i j A) (plane i (1-(j:ℤ)) B)) := by
  have g := h.section_jobs f
  rcases depth_two f.split (show cap w i = 1 by rw [cap_apply,two];rfl) with hu|hv
  · right
    refine ⟨hu,fun j _ => ?_⟩
    have eq := (g.2 {i} (by simp [Flat,hu])).plane_lags h.insideA (inverted_inside h.insideB) j
    rw [plane_other,two,show (2:ℤ)-1 = 1 by decide] at eq
    have hb : plane i (1-(j:ℤ)) B ⊆ box w := (filter_subset _ _).trans h.insideB
    exact fun d => (eq d).trans (inversion_lags hb d)
  · exact .inl ⟨hv,fun j _ =>
      (g.1 {i} (by simp [Flat,hv])).plane_lags h.insideA h.insideB j⟩

/-- Every ordered difference between the upper and lower plane, with
multiplicities. -/
def crossLags (i : ι) (A : Routing.Mask ι) :=
  (plane i 1 A ×ˢ plane i 0 A).val.map (fun p => p.1 - p.2)

theorem cross_exact (ha : A ⊆ box w) (two : w i = 2) :
    crossLags i A = (lags A).filter (fun t => t i = 1) := by
  have e : plane i 1 A ×ˢ plane i 0 A =
      (A ×ˢ A).filter (fun p => (p.1 - p.2) i = 1) := by
    ext ⟨p,q⟩
    simp only [plane,mem_product,mem_filter,Pi.sub_apply]
    constructor
    · rintro ⟨⟨hp,ep⟩,⟨hq,eq⟩⟩
      exact ⟨⟨hp,hq⟩,by omega⟩
    rintro ⟨⟨hp,hq⟩,eq⟩
    have := mem_box.mp (ha hp) i
    have := mem_box.mp (ha hq) i
    exact ⟨⟨hp,by omega⟩,⟨hq,by omega⟩⟩
  rw [crossLags,e,lags,Multiset.filter_map]
  rfl

theorem same_cross (ha : A ⊆ box w) (hb : B ⊆ box w)
    (same : Homometric A B) (two : w i = 2) :
    crossLags i A = crossLags i B := by
  rw [cross_exact ha two,cross_exact hb two,hom_iff_lags.mp same]

namespace Laurent
open Manifest (Axis)
abbrev Word := ZMod (2^64)

theorem unit_odd (n : ℕ) (odd : Odd n) : IsUnit (n : Word) :=
  (ZMod.isUnit_iff_coprime _ _).mpr (odd.coprime_two_right.pow_right _)

/-- Evaluate the cross-layer Laurent polynomial at (t, t^width).
A unit is used so that negative exponents are defined. -/
def evaluate (width : ℤ) (t : Wordˣ) (A : Routing.Mask Axis) : Word :=
  ((crossLags 2 A).map (fun d => ((t^(d 0 + width * d 1) : Wordˣ) : Word))).sum

theorem check {w : Point Axis} {A B : Routing.Mask Axis}
    (ha : A ⊆ box w) (hb : B ⊆ box w) (same : Homometric A B) (two : w 2 = 2)
    (n : ℕ) (odd : Odd n) :
    evaluate (w 0) (unit_odd n odd).unit A = evaluate (w 0) (unit_odd n odd).unit B := by
  rw [evaluate,evaluate,same_cross ha hb same two]

end Laurent
end Diffraction.Enumeration
