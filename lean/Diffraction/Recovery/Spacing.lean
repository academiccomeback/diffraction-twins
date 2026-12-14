import Diffraction.Recovery.Parity

/-!
# Exact size of the parity detector's separation

These bounds concern all binary images of a fixed positive rectangular
shape. The lower bound follows by subtracting the recovered integers.
The upper bound places all `2^N` contrasts in `2^N-1` closed bins.
-/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Recovery
open Diffraction.General AddMonoidAlgebra

variable {w h : ℕ} {θ : ℝ} {p q : XY}

private theorem raster_site (w : ℕ) (bs : List Bool) (x y : ℤ)
    (hn : atXY (raster w bs) x y ≠ 0) :
    ∃ n < bs.length, (↑(n%w : ℕ) : ℤ) = x ∧ (↑(n/w : ℕ) : ℤ) = y := by
  induction bs with
  | nil => exact False.elim (hn rfl)
  | cons b bs ih =>
    rw [List.length_cons]
    by_cases he : (↑(bs.length%w : ℕ) : ℤ) = x ∧ (↑(bs.length/w : ℕ) : ℤ) = y
    · exact ⟨bs.length,Nat.lt_succ_self _,he⟩
    have hz : atXY (pixel w bs.length) x y = 0 := by rw [pixel,dot_at,if_neg he]
    have hh : atXY (raster w bs) x y ≠ 0 := by
      intro he'
      apply hn
      cases b <;> simp [raster,atXY] at he' hz ⊢ <;> omega
    obtain ⟨n,hn',hxy⟩ := ih hh
    exact ⟨n,by omega,hxy⟩

theorem raster_binary (w : ℕ) (bs : List Bool) : General.Binary (raster w bs) := by
  induction bs with
  | nil => exact fun _ _ => Or.inl rfl
  | cons b bs ih =>
    cases b
    · simpa [raster] using ih
    intro x y
    have heq (a b : XY) : atXY (a+b) x y = atXY a x y + atXY b x y := by
      simp only [atXY,coeff_add,Finsupp.add_apply]
    rw [raster,if_pos rfl, heq, pixel,dot_at]
    split
    · rename_i he
      have hz : atXY (raster w bs) x y = 0 := by
        by_contra hn
        obtain ⟨n,hn',hx,hy⟩ := raster_site w bs x y hn
        have h₁ : n%w = bs.length%w := by exact_mod_cast hx.trans he.1.symm
        have h₂ : n/w = bs.length/w := by exact_mod_cast hy.trans he.2.symm
        have he' := Nat.mod_add_div n w
        rw [h₁,h₂,Nat.mod_add_div] at he'
        omega
      exact Or.inr (by rw [hz,zero_add])
    · rw [add_zero]
      exact ih x y

theorem raster_box (hw : 0 < w) {bs : List Bool} (hl : bs.length = w*h) :
    InBox w h (raster w bs) := by
  intro x y hn
  obtain ⟨n,hn',rfl,rfl⟩ := raster_site w bs x y hn
  have hx := Nat.mod_lt n hw
  have hy : n / w < h := (Nat.div_lt_iff_lt_mul hw).2 (by rwa [Nat.mul_comm, ← hl])
  exact ⟨Int.natCast_nonneg _, by exact_mod_cast hx, Int.natCast_nonneg _, by exact_mod_cast hy⟩

theorem raster_injective {a b : List Bool} (hl : a.length = b.length)
    (he : raster w a = raster w b) : a = b := by
  apply Decoder.injective_at_length hl
  have h := raster_contrast w parity_angle a
  rw [hl, he, raster_contrast w parity_angle b] at h
  exact_mod_cast h.symm

/-- No two distinct images can have contrasts closer than one unit of
the last recoverable place. -/
theorem spacing_lower (hw : 0 < w) (hc : Real.cos θ = 1/4)
    (hp : General.Binary p) (hb : InBox w h p) (hq : General.Binary q) (hb' : InBox w h q)
    (hne : p ≠ q) :
    1/(2:ℝ)^(w*h) ≤ |contrast w θ p - contrast w θ q| := by
  have hd : Decoder.code (pixelBits w p (w*h)) ≠ Decoder.code (pixelBits w q (w*h)) := by
    intro he
    have he' := Decoder.injective_at_length (by simp) he
    apply hne
    rw [← raster_bits hw hp hb, he', raster_bits hw hq hb']
  rw [div_le_iff₀' (by positivity), ← abs_of_pos (show 0 < (2:ℝ)^(w*h) by positivity),
    ← abs_mul, mul_sub, scaled_contrast hw hp hb hc, scaled_contrast hw hq hb' hc]
  exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hd)

private theorem close_values {α : Type} [Fintype α] (f : α → ℝ) {n : ℕ}
    (hn : 0 < n) (hcard : n < Fintype.card α) {B : ℝ} (hB : 0 < B) (hf : ∀ a, |f a| ≤ B) :
    ∃ a b, a ≠ b ∧ |f a - f b| ≤ 2*B/n := by
  let δ := 2*B/n
  have hδ : 0 < δ := by unfold δ; positivity
  let bucket (a : α) := min (n-1) ⌊(f a+B) / δ⌋₊
  have hbin (a : α) : (bucket a : ℝ)*δ ≤ f a+B ∧ f a+B ≤ (bucket a + 1 : ℝ)*δ := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hf a)
    constructor
    · rw [← le_div_iff₀ hδ]
      exact le_trans (Nat.cast_le.mpr (min_le_right _ _))
        (Nat.floor_le (div_nonneg (by linarith) hδ.le))
    · unfold bucket
      rcases le_total (n-1) ⌊(f a+B) / δ⌋₊ with h | h
      · rw [min_eq_left h, Nat.cast_sub hn, Nat.cast_one, sub_add_cancel]
        have hne : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
        rw [show (n:ℝ)*δ = 2*B by unfold δ; field_simp]
        linarith
      · rw [min_eq_right h, ← div_le_iff₀ hδ]
        exact (Nat.lt_floor_add_one _).le
  let label (a : α) : Fin n := ⟨bucket a, lt_of_le_of_lt (min_le_left _ _) (by omega)⟩
  obtain ⟨a,b,hab,he⟩ := Fintype.exists_ne_map_eq_of_card_lt label (by simpa using hcard)
  have h₁ := hbin a
  have h₂ := hbin b
  have he' : bucket a = bucket b := congrArg Fin.val he
  rw [he'] at h₁
  refine ⟨a,b,hab,abs_sub_le_iff.mpr ?_⟩
  change f a - f b ≤ δ ∧ f b - f a ≤ δ
  constructor <;> linarith

/-- Some pair of different masks lies within the stated exponential
upper bound, at any angle. -/
theorem spacing_upper (hw : 0 < w) (hh : 0 < h) (θ : ℝ) :
    ∃ p q, General.Binary p ∧ InBox w h p ∧ General.Binary q ∧ InBox w h q ∧
      p ≠ q ∧ |contrast w θ p - contrast w θ q| ≤ 4*(w*h:ℕ)/((2:ℝ)^(w*h)-1) := by
  let f := fun a : Fin (w*h) → Bool => contrast w θ (raster w (List.ofFn a))
  have hn : 1 < (2:ℕ)^(w*h) := one_lt_pow₀ (by decide) (Nat.mul_pos hw hh).ne'
  obtain ⟨a,b,hne,hclose⟩ := close_values f (n := 2^(w*h)-1) (B := 2*(w*h:ℕ))
    (by omega) (by simp) (by positivity)
    (fun a => by simpa [f] using contrast_bound w θ (List.ofFn a))
  refine ⟨raster w (List.ofFn a),raster w (List.ofFn b),
    raster_binary _ _,raster_box hw List.length_ofFn,
    raster_binary _ _,raster_box hw List.length_ofFn,?_,?_⟩
  · exact fun he => hne (List.ofFn_injective (raster_injective (by simp) he))
  · rw [Nat.cast_sub hn.le, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat,
      ← mul_assoc, show (2:ℝ)*2=4 by norm_num] at hclose
    exact hclose

private def bitsA : List Bool := [false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,true]
private def bitsB : List Bool := [true,false,false,true,true,true,false,false,true,true,true,true,true,false,false,false,true,false]

/-- Two explicit words attain the lower bound for every 18-cell shape.
Together with `spacing_lower` this certifies the exact minimum. -/
theorem spacing_sharp_18 (hw : 0 < w) (hn : w*h = 18) (hc : Real.cos θ = 1/4) :
    ∃ p q, General.Binary p ∧ InBox w h p ∧ General.Binary q ∧ InBox w h q ∧
      p ≠ q ∧ |contrast w θ p - contrast w θ q| = 1/(2:ℝ)^18 := by
  have ha : bitsA.length = 18 := rfl
  have hb : bitsB.length = 18 := rfl
  have h₁ : Decoder.code bitsA = 409600 := by decide +kernel
  have h₂ : Decoder.code bitsB = 409601 := by decide +kernel
  refine ⟨raster w bitsA,raster w bitsB,
    raster_binary _ _,raster_box hw (ha.trans hn.symm),
    raster_binary _ _,raster_box hw (hb.trans hn.symm),?_,?_⟩
  · intro he
    rw [raster_injective (ha.trans hb.symm) he] at h₁
    omega
  have hA := raster_contrast w hc bitsA
  have hB := raster_contrast w hc bitsB
  rw [ha,h₁] at hA
  rw [hb,h₂] at hB
  apply Eq.trans (abs_of_neg (by norm_num at hA hB; linarith))
  norm_num at hA hB ⊢
  linarith

end Diffraction.Recovery
