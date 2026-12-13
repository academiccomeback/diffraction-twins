import Diffraction.Barrier
import Diffraction.Optics

/-! The more efficient, repeated-gap family. The G and T arguments are
formal placeholders for 1+x^7+...+x^(7(s-1)) and x^(7s). The expansion
identities actually hold even without imposing these substitutions. -/
set_option autoImplicit false
namespace Diffraction.Repeater
open Barrier
section
variable {R : Type*} [CommSemiring R]

def p (x G T : R) := (1+x)*(G+T)+x^4*G
def q (x G : R) := 1+x^6*G

def wire (x y G T : R) :=
  p x G T + y*(1+(x+x^2+x^3+x^4)*(G+T)+(x^5+x^6+x^7)*G)
    + y^2*(x+x^3+(x^7+x^9)*G)
def gap (x y G T : R) :=
  ((1+x+x^2+x^3)*(G+T)+(x^4+x^6)*G) +
  y*(1+x^2+(x^3+x^4)*(G+T)+(x^6+x^7+x^8)*G) + y^2*(x^3+x^9*G)

theorem wire_factor (x y G T : R) :
    wire x y G T = (p x G T + y*q x G)*Optics.vr x y := by
  unfold wire p q Optics.vr
  ring

theorem gap_factor (x y G T : R) :
    gap x y G T = (p x G T + y*q x G)*Optics.v x y := by
  unfold gap p q Optics.v
  ring

theorem equal_power {x y a b : R} (hx : x*a = 1) (hy : y*b = 1)
    (G T H D u v : R) :
    wire x y G T * u * (wire a b H D * v) = gap x y G T * u * (gap a b H D * v) := by
  rw [wire_factor,wire_factor,gap_factor,gap_factor,Optics.reflected hx hy,
    Optics.reflected ((mul_comm a x).trans hx) ((mul_comm b y).trans hy)]
  conv =>
    rhs
    rw [← mul_one ((p x G T + y*q x G) * Optics.v x y * u *
       ((p a H D + b*q a H) * Optics.v a b * v)),
       ← show (x*a)^3*(y*b) = 1 by rw [hx,hy]; ring]
  ring
end

def live (r s : ℕ) : Board := fun x y =>
  (y < r ∧ x < 7*s+2 ∧ (x%7 = 0 ∨ x%7 = 1 ∨ x%7 = 4)) ∨
  (r ≤ y ∧ y < 2*r ∧ x < 7*s+5) ∨
  (2*r ≤ y ∧ y < 3*r ∧ (x = 1 ∨ x = 3 ∨
     (7 ≤ x ∧ x ≤ 7*s+2 ∧ (x%7 = 0 ∨ x%7 = 2))))

def dead (r s : ℕ) : Board := fun x y =>
  (y < r ∧ x < 7*s+4 ∧ x%7 ≠ 5) ∨
  (r ≤ y ∧ y < 2*r ∧ x < 7*s+5 ∧
     (x = 0 ∨ x = 2 ∨ x%7 = 3 ∨ x%7 = 4 ∨
       (6 ≤ x ∧ x ≤ 7*s+1 ∧ (x%7 = 0 ∨ x%7 = 1 ∨ x%7 = 6)))) ∨
  (2*r ≤ y ∧ y < 3*r ∧ (x = 3 ∨ (9 ≤ x ∧ x ≤ 7*s+2 ∧ x%7 = 2)))

theorem contacts (r s y : ℕ) :
    (live r s 0 y ↔ dead r s 0 y) ∧ (live r s (7*s+4) y ↔ dead r s (7*s+4) y) := by
  unfold live dead
  omega

theorem resilient {r s : ℕ} {E : Edits} (h : E.card < r) :
    crosses (edited (live r s) E) (7*s+5) := by
  obtain ⟨y,lo,hi,free⟩ := untouched E Prod.snd r r h
  have solid (i : ℕ) (l : i < 7*s+5) : edited (live r s) E i y :=
    .inl ⟨.inr (.inl ⟨lo,by omega,l⟩),fun e => free (i,y) e rfl⟩
  exact ⟨y, row (.start (solid 0 (by omega))) (Nat.zero_le _) (fun i _ hi => solid i (by omega))⟩

theorem interrupted {r s : ℕ} {E : Edits} (h : E.card < s) :
    ¬ crosses (edited (dead r s) E) (7*s+5) := by
  obtain ⟨i,_,hi,free⟩ := untouched E (fun p => p.1/7) 0 s h
  have empty (j : ℕ) : ¬ edited (dead r s) E (7*i+5) j := by
    rintro (⟨p,_⟩ | ⟨_,p⟩)
    · unfold dead at p
      omega
    · apply free (7*i+5,j) p
      change (7*i+5)/7 = i
      omega
  rintro ⟨y,t⟩
  have := barrier empty t
  omega

theorem cut (r s : ℕ) :
    ∃ E : Edits, E.card ≤ r ∧ ¬ crosses (edited (live r s) E) (7*s+5) := by
  let E : Edits := (Finset.Ico r (2*r)).image (fun y => (2,y))
  refine ⟨E,?_,?_⟩
  · apply Finset.card_image_le.trans
    rw [Nat.card_Ico]
    omega
  · have empty (j : ℕ) : ¬ edited (live r s) E 2 j := by
      have hm : (2,j) ∈ E ↔ r ≤ j ∧ j < 2*r := by simp [E, Finset.mem_image]
      unfold edited live
      rw [hm]
      omega
    rintro ⟨y,t⟩
    have := barrier empty t
    omega

theorem bridge {r : ℕ} (s : ℕ) (hr : 0 < r) :
    ∃ E : Edits, E.card ≤ s ∧ crosses (edited (dead r s) E) (7*s+5) := by
  let E : Edits := (Finset.range s).image (fun i => (7*i+5,r-1))
  refine ⟨E,?_,r,?_⟩
  · apply Finset.card_image_le.trans
    rw [Finset.card_range]
  · have hm (x y : ℕ) : (x,y) ∈ E ↔ x%7 = 5 ∧ x < 7*s ∧ y = r-1 := by
      simp only [E, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
      constructor
      · rintro ⟨i,h,eq,eq'⟩
        omega
      · rintro ⟨m,l,k⟩
        exact ⟨x/7, by omega, by omega, by omega⟩
    have top (i : ℕ) (hi : i ≤ 7*s+3) : edited (dead r s) E i (r-1) := by
      unfold edited dead
      rw [hm]
      omega
    have mid (i : ℕ) (lo : 7*s+3 ≤ i) (hi : i ≤ 7*s+4) : edited (dead r s) E i r := by
      unfold edited dead
      rw [hm]
      omega
    have h : Reach (edited (dead r s) E) (7*s+3) (r-1) :=
      row (.start (top 0 (by omega))) (Nat.zero_le _) (fun i _ hi => top i hi)
    have bend := Reach.step h (mid (7*s+3) (by omega) (by omega))
      (.inr ⟨rfl,.inl (by omega)⟩)
    exact row bend (by omega) (fun i lo hi => mid i (by omega) (by omega))

#print axioms equal_power
#print axioms contacts
#print axioms resilient
#print axioms interrupted
#print axioms cut
#print axioms bridge
end Diffraction.Repeater
