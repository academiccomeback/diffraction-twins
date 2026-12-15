import Diffraction.Atlas.P25Parts
import Diffraction.Atlas.P25Blank82

/-! Count the exceptional pairs by their row-major codes. The membership
check includes the exact integer autocorrelation, budget, clean-pair
exclusion, contact condition and both nontriviality conditions. -/
set_option autoImplicit false
namespace Diffraction.Atlas.P25
open Finset Routing Enumeration Enumeration.Manifest Enumeration.Grid

def extrasFit (x : Entry) : Bool :=
  (extra x).all fun z => z.1 < 2^x.s.volume && z.2 < 2^x.s.volume

def flag (x : Entry) (k : ℕ) (p : ℕ × ℕ) : Bool :=
  samePower x.s p.1 p.2 && (p.1 != x.a || p.2 != x.b) &&
  mass x.s.volume (x.a ^^^ p.1) ≤ k && mass x.s.volume (x.b ^^^ p.2) ≤ k &&
  sameEnds x.s p.1 p.2 && p.1 != p.2 && reverseBits x.s p.1 != p.2

noncomputable section
variable {x : Entry} {k : ℕ} {p : ℕ × ℕ} {A B : Routing.Mask Axis}

def codes (x : Entry) (p : Pair) : ℕ × ℕ := (encode x.s p.1,encode x.s p.2)
def decodePair (x : Entry) (p : ℕ × ℕ) : Pair := (pixels x.s p.1,pixels x.s p.2)

theorem codes_decode (fit : extrasFit x = true) (m : p ∈ extra x) :
    codes x (decodePair x p) = p := by
  have e := List.all_eq_true.mp fit _ m
  simp only [Bool.and_eq_true,decide_eq_true_eq] at e
  rw [codes,decodePair,encode_pixels e.1,encode_pixels e.2]

theorem decode_codes {q : Pair} (h : q ∈ sporadic x k) : decodePair x (codes x q) = q := by
  rw [decodePair,codes,pixels_encode h.1.1.insideP,pixels_encode h.1.1.insideQ]

theorem flag_iff (v : Verified x) (vol : x.s.volume < 128)
    (fit : extrasFit x = true) (m : p ∈ extra x) :
    flag x k p = true ↔ decodePair x p ∈ sporadic x k := by
  have e := List.all_eq_true.mp fit _ m
  simp only [Bool.and_eq_true,decide_eq_true_eq] at e
  have same {a b : ℕ} (ha : a < 2^x.s.volume) (hb : b < 2^x.s.volume) :
      a ≠ b ↔ pixels x.s a ≠ pixels x.s b :=
    not_congr ⟨fun eq => by rw [eq],pixels_inj ha hb⟩
  have a : x.a < 2^x.s.volume := v.codeA ▸ encode_lt v.robust.insideA
  have b : x.b < 2^x.s.volume := v.codeB ▸ encode_lt v.robust.insideB
  rw [flag]
  simp only [Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,decide_eq_true_eq,power_iff vol,
    same e.1 a,same e.2 b,same e.1 e.2,same (show reverseBits x.s p.1 < 2^x.s.volume from
      marks_small) e.2,reverse_pixels,← distance_eq,sameEnds_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨hom,ne⟩,u⟩,w⟩,contact⟩,different⟩,turned⟩
    exact ⟨⟨⟨inside _ _,inside _ _,hom,ne,u,w⟩,contact⟩,different,turned⟩
  · rintro ⟨⟨h,contact⟩,different,turned⟩
    exact ⟨⟨⟨⟨⟨⟨h.same,h.changed⟩,h.first⟩,h.second⟩,contact⟩,different⟩,turned⟩

theorem sporadic_card (v : Verified x) (vol : x.s.volume < 128) (fit : extrasFit x = true)
    (c : Classified x k)
    (endpoints : ∀ ⦃P Q⦄, Optical x k P Q → Match 0 (dims x.s) P Q → HasEnd x.s P) :
    (sporadic x k).ncard = ((extra x).filter (flag x k)).toFinset.card := by
  have inj : Set.InjOn (codes x) (sporadic x k) := by
    intro p hp q hq e
    rw [← decode_codes hp,← decode_codes hq,e]
  have setEq : codes x '' sporadic x k = ↑((extra x).filter (flag x k)).toFinset := by
    ext z
    rw [mem_coe,List.mem_toFinset,List.mem_filter]
    constructor
    · rintro ⟨q,h,rfl⟩
      have loc : codes x q ∈ extra x :=
        c ⟨h.1.1,h.1.2,endpoints h.1.1 h.1.2,h.2.1,h.2.2⟩
      exact ⟨loc,(flag_iff v vol fit loc).mpr (by rwa [decode_codes h])⟩
    · rintro ⟨hz,h⟩
      exact ⟨_,(flag_iff v vol fit hz).mp h,codes_decode fit hz⟩
  rw [← inj.ncard_image,setEq,Set.ncard_coe_finset]

theorem end82 : ∀ ⦃A B⦄, Optical ex82 8 A B → Match 0 (dims ex82.s) A B → HasEnd ex82.s A :=
  fun _ _ => present (by decide) (by decide +kernel) (by decide +kernel) empty82

theorem end146 : ∀ ⦃A B⦄, Optical ex146 8 A B → Match 0 (dims ex146.s) A B → HasEnd ex146.s A :=
  fun _ _ => present (by decide) (by decide +kernel) (by decide +kernel) empty146

theorem hard146eight : Classified ex146 8 := by
  intro A B h
  exact hard146 ⟨h.optical.weaken (by decide),h.contacts,h.present,h.different,h.asymmetric⟩

theorem sporadic82 (v : Verified ex82) : (sporadic ex82 8).ncard = 2 := by
  rw [sporadic_card v (by decide) (by decide +kernel) hard82 end82]
  decide +kernel

theorem sporadic146 (v : Verified ex146) : (sporadic ex146 8).ncard = 0 := by
  rw [sporadic_card v (by decide) (by decide +kernel) hard146eight end146]
  decide +kernel

end
end Diffraction.Atlas.P25
