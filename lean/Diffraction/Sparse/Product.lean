import Diffraction.Sparse.Catalog
import Diffraction.Optics.Layers
import Diffraction.Atlas.Translation

set_option autoImplicit false
noncomputable section
namespace Diffraction.Sparse
open Atlas Optics
open Finset Routing

open Enumeration Enumeration.Manifest Enumeration.Grid


/-! Every ordered lag projects by the same integer linear map.
The projection can have aliases, so equality is only a necessary
condition at this stage. -/

variable {s : Shape} {A B : Routing.Mask Axis} {m : ℕ}

def eval (f : Point Axis → ℤ) (c : ℕ) (A : Routing.Mask Axis) : ℕ :=
  (∑ p ∈ A, 2^(f p).toNat) * ∑ p ∈ A, 2^((c:ℤ)-f p).toNat

theorem eval_lags {f : Point Axis → ℤ} {c : ℕ}
    (lin : ∀ p q, f (p-q) = f p - f q)
    (lim : ∀ p ∈ A, 0 ≤ f p ∧ f p ≤ c) :
    eval f c A = ((Enumeration.lags A).map (fun d => (2:ℕ)^((c:ℤ)+f d).toNat)).sum := by
  rw [eval,Enumeration.lags,Multiset.map_map]
  change _ = ∑ z ∈ A ×ˢ A, 2^((c:ℤ)+f (z.1-z.2)).toNat
  rw [sum_product,sum_mul]
  apply sum_congr rfl
  intro p hp
  rw [mul_sum]
  refine sum_congr rfl fun q hq => ?_
  have a := lim p hp
  have b := lim q hq
  dsimp only
  rw [← pow_add,lin]
  congr 1;omega

theorem form_lin (s : Shape) (p q : Point Axis) :
    Atlas.form s (p-q) = Atlas.form s p - Atlas.form s q := by
  simp only [Atlas.form,Pi.sub_apply]
  ring

theorem form_bound (h : A ⊆ box (dims s)) (p : Point Axis) (hp : p ∈ A) :
    0 ≤ Atlas.form s p ∧ Atlas.form s p ≤ ↑(s.volume-1) := by
  rw [form_pos (h hp)]
  have := pos_lt (h hp)
  omega

theorem mask_eval (s : Shape) (m : ℕ) (f : ℕ → ℕ) :
    (∑ p ∈ pixels s m, f (pos s p)) = votes s.volume m f := by
  rw [pixels_sum,total_sum];rfl

theorem read_product (h : m < 2^s.volume) :
    eval (Atlas.form s) (s.volume-1) (pixels s m) = projection s.volume m := by
  have front :
      (∑ p ∈ pixels s m, (2:ℕ)^(Atlas.form s p).toNat) = m := by
    calc
      _ = ∑ p ∈ pixels s m, 2^pos s p := sum_congr rfl fun p hp =>
        by rw [form_pos (inside _ _ hp),Int.toNat_natCast]
      _ = _ := (mask_eval s m (fun i => 2^i)).trans (value_two h)
  rw [eval,projection,front]
  congr 1
  calc
    _ = ∑ p ∈ pixels s m, 2^(s.volume-1-pos s p) := by
      refine sum_congr rfl fun p hp => ?_
      rw [form_pos (inside _ _ hp)]
      congr 1;omega
    _ = _ := by
      rw [mask_eval s m (fun i => 2^(s.volume-1-i)),
        ← reflected_votes s.volume m (fun i => 2^i)]
      exact value_two (rev_small _ _)

theorem required (u : A ⊆ box (dims s)) (v : B ⊆ box (dims s))
    (e : Homometric A B) :
    projection s.volume (encode s A) = projection s.volume (encode s B) := by
  rw [← read_product (encode_lt u),← read_product (encode_lt v),
    pixels_encode u,pixels_encode v,eval_lags (form_lin s) (form_bound u),
    eval_lags (form_lin s) (form_bound v),hom_iff_lags.mp e]

end Diffraction.Sparse
