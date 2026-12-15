import Diffraction.Optics.Projection

set_option autoImplicit false
noncomputable section
namespace Diffraction.Optics
open Atlas
open Finset Routing

open Enumeration Enumeration.Manifest Enumeration.Grid


/-! For two layers, the middle z coefficient gives a sum of two
powers and the product of the outer coefficients gives their product.
Their unordered pair is therefore fixed. We use that fact at base four,
and both outer coefficients at base two in either orientation. -/

def profile (n a : ℕ) := spread n a * spread n (rev n a)

structure Aligned (n a c b d : ℕ) : Prop where
  first : profile n a = profile n b
  second : profile n c = profile n d
  outer : a * rev n c = b * rev n d
  inner : c * rev n a = d * rev n b

variable {s : Shape} {n a c b d u v : ℕ}

theorem Aligned.swap (h : Aligned n a c b d) : Aligned n b d a c :=
  ⟨h.first.symm,h.second.symm,h.outer.symm,h.inner.symm⟩

theorem Aligned.turn (h : Aligned n a c b d) : Aligned n c a d b :=
  ⟨h.second,h.first,h.inner,h.outer⟩

theorem coeffs {a b c d e f g h : ℕ}
    (eq : ∀ t : ℕ, (a + c*t)*(e*t+g) = (b + d*t)*(f*t+h)) :
    a*g = b*h ∧ c*e = d*f ∧ a*e + c*g = b*f + d*h := by
  have p := eq 0
  have q := eq 1
  have r := eq 2
  simp only [mul_zero,add_zero,zero_add] at p
  refine ⟨p,?_⟩
  constructor <;> nlinarith only [p,q,r]

theorem match_two {a b c d : ℕ}
    (add : a+c = b+d) (mul : a*c = b*d) :
    (a = b ∧ c = d) ∨ (a = d ∧ c = b) := by
  have t : ((a:ℤ)-b)*(a-d) = 0 := by
    zify at add mul
    nlinarith only [mul, congrArg (fun x : ℤ => (a:ℤ)*x) add]
  rcases mul_eq_zero.mp t with h|h
  · left;omega
  right;omega

theorem projection (depth : s.depth = 2) (h : Homometric (pixels s u) (pixels s v))
    (r t : ℕ) :
    let n := area s
    let a := low n u
    let c := high n u
    let b := low n v
    let d := high n v
    (value r n a + value r n c*t) * (value r n (rev n a)*t + value r n (rev n c)) =
      (value r n b + value r n d*t) * (value r n (rev n b)*t + value r n (rev n d)) := by
  have eq := product_eq depth r t (inside s u)
  rw [hom_iff_lags.mp h,← product_eq depth r t (inside s v),
    front_sum depth,back_sum depth,front_sum depth,back_sum depth] at eq
  exact eq

theorem two_views (depth : s.depth = 2) (h : Homometric (pixels s u) (pixels s v))
    (hu : u < 2^s.volume) (hv : v < 2^s.volume) :
    let n := area s
    let a := low n u
    let c := high n u
    let b := low n v
    let d := high n v
    Aligned n a c b d ∨ Aligned n a c (rev n d) (rev n b) := by
  have h4 := coeffs (projection depth h 4)
  have h2 := coeffs (projection depth h 2)
  rw [volume_two depth] at hu hv
  simp only [value_four] at h4
  simp only [value_two (rev_small _ _),value_two (low_small _ _),
    value_two (high_small hu),value_two (high_small hv)] at h2
  dsimp only
  have t {j k l m p q r y : ℕ} (x : j*r = l*y) (z : k*p = m*q) :
      (j*p)*(k*r) = (l*q)*(m*y) := by
    calc
      _ = (j*r)*(k*p) := by ring
      _ = _ := by rw [x,z];ring
  rcases match_two h4.2.2 (t h4.1 h4.2.1) with eq | eq
  · exact .inl ⟨eq.1,eq.2,h2.1,h2.2.1⟩
  right
  constructor
  · rw [profile,profile,rev_rev (high_small hv),eq.1,mul_comm]
  · rw [profile,profile,rev_rev (low_small _ _),eq.2,mul_comm]
  · rw [rev_rev (low_small _ _),h2.1,mul_comm]
  · rw [rev_rev (high_small hv),h2.2.1,mul_comm]

end Diffraction.Optics
