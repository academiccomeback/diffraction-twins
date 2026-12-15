import Diffraction.Atlas.Symmetry
import Diffraction.Atlas.Padded

set_option autoImplicit false
noncomputable section
namespace Diffraction.Atlas
open Finset Routing

open Enumeration Enumeration.Manifest Enumeration.Grid


/-! The page 25 notion of a trivial pair permits translations that move
the tight subbox as well as central inversion about any centre. -/

def Translate (A B : Routing.Mask Axis) : Prop :=
  ∃ d : Point Axis, B = A.image (fun p => p+d)

def TrivialPair (A B : Routing.Mask Axis) : Prop :=
  Translate A B ∨ ∃ d : Point Axis, B = A.image (fun p => d-p)

def form (s : Shape) (p : Point Axis) : ℤ :=
  p 0 + s.width * (p 1 + s.height * p 2)

variable {s : Shape} {A B : Routing.Mask Axis} {a b i : ℕ}

theorem form_pos {p : Point Axis} (hp : p ∈ box (dims s)) :
    form s p = (pos s p : ℤ) := by
  have h := coords.mp hp
  simp only [pos,form,Nat.cast_add,Nat.cast_mul,Int.toNat_of_nonneg h.1.1,
    Int.toNat_of_nonneg h.2.1.1,Int.toNat_of_nonneg h.2.2.1]

theorem form_add (s : Shape) (p d : Point Axis) : form s (p+d) = form s p + form s d := by
  simp only [form,Pi.add_apply]
  ring

theorem code_shift {d : Point Axis}
    (u : A ⊆ box (dims s)) (v : B ⊆ box (dims s)) (e : B = A.image (fun p => p+d))
    (hd : 0 ≤ form s d) :
    encode s A <<< (form s d).toNat = encode s B := by
  subst B
  rw [encode,encode,sum_image (fun p _ q _ h => add_right_cancel h),
    Nat.shiftLeft_eq,sum_mul]
  refine sum_congr rfl fun p hp => ?_
  have t := form_add s p d
  rw [form_pos (u hp),form_pos (v (mem_image_of_mem _ hp))] at t
  have e : pos s (p+d) = pos s p + (form s d).toNat := by omega
  rw [e,Nat.shiftLeft_eq,Nat.shiftLeft_eq,pow_add,mul_assoc]

def incomparable (n a b : ℕ) : Bool :=
  a != 0 && b != 0 && every (fun i => (a <<< i != b) && (b <<< i != a)) n

theorem bigger {n : ℕ} (q : b < 2^n) (h : a ≠ 0) (e : a <<< i = b) : i < n := by
  by_contra! le
  have p := Nat.pow_le_pow_right (show 0 < 2 by decide) le
  rw [← e,Nat.shiftLeft_eq] at q
  exact (not_lt_of_ge (p.trans (Nat.le_mul_of_pos_left _ (by omega)))) q

theorem incomparable_shift (h : incomparable s.volume (encode s A) (encode s B) = true)
    (u : A ⊆ box (dims s)) (v : B ⊆ box (dims s)) :
    ¬ Translate A B := by
  simp only [incomparable,Bool.and_eq_true,bne_iff_ne,every_iff] at h
  rintro ⟨d,e⟩
  by_cases pos : 0 ≤ form s d
  · have t := code_shift u v e pos
    exact (h.2 _ (bigger (encode_lt v) h.1.1 t)).1 t
  have neg : 0 ≤ form s (-d) := by
    rw [show form s (-d) = -form s d by simp [form];ring]
    omega
  have eq : A = B.image (fun p => p + -d) := by rw [e,image_image]; simp
  have t := code_shift v u eq neg
  exact (h.2 _ (bigger (encode_lt u) h.1.2 t)).2 t


theorem one_step (sa : a < 2^s.volume)
    (e : a <<< 1 = b) (cl : a &&& hiX s = 0) : Translate (pixels s a) (pixels s b) := by
  let d := xyz 1 0 0
  have sh : form s d = 1 := by simp [form,d]
  have v : (pixels s a).image (fun p => p+d) ⊆ box (dims s) := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    have hp' := coords.mp (inside s a hp)
    have eq : p 0 + 1 ≠ dims s 0 := fun t => at_right.mpr ⟨p,hp,t⟩ cl
    simp only [dims,xyz_x] at eq
    simp only [coords,d,Pi.add_apply,xyz_x,xyz_y,xyz_z]
    omega
  have shift := code_shift (inside s a) v (d:=d) rfl (by omega)
  rw [sh,encode_pixels sa,show Int.toNat 1 = 1 from rfl,e] at shift
  exact ⟨d,by rw [shift,pixels_encode v]⟩

theorem reversed (s : Shape) (a : ℕ) :
    pixels s (change s 7 a) = (pixels s a).image (fun p => origin s - p) := by
  have h : 7 < sym s := by rw [sym];split <;> decide
  have eq (p : Point Axis) : transform s 7 p = origin s - p := by
    rw [coords_eq]
    exact ⟨rfl,rfl,rfl⟩
  ext p
  constructor
  · intro hp
    have t := (change_iff h (inside _ _ hp)).mp hp
    rw [eq] at t
    exact mem_image.mpr ⟨_,t,by simp⟩
  intro hp
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  have t := transform_mem h (inside s a hq)
  rw [eq] at t
  rw [change_iff h t,eq,sub_sub_cancel]
  exact hq

theorem reverse_alt (s : Shape) (a b : ℕ) :
    TrivialPair (pixels s a) (pixels s b) ↔
    Translate (pixels s a) (pixels s b) ∨ Translate (pixels s (change s 7 a)) (pixels s b) := by
  rw [TrivialPair,reversed]
  apply or_congr_right
  unfold Translate
  constructor
  · rintro ⟨d,e⟩
    refine ⟨d - origin s,?_⟩
    rw [image_image,e]
    congr 1; funext p; dsimp only [Function.comp_apply]; abel
  rintro ⟨d,e⟩
  refine ⟨origin s + d,?_⟩
  rw [image_image] at e
  rw [e];congr 1;funext p; dsimp only [Function.comp_apply]; abel

def obvious (s : Shape) (p : Pair) :=
  change s 7 p.1 == p.2 || (p.1 <<< 1 == p.2 && (p.1 &&& hiX s) == 0)

def separated (s : Shape) (p : Pair) :=
  incomparable s.volume p.1 p.2 && incomparable s.volume (change s 7 p.1) p.2

theorem obvious_ok (sa : a < 2^s.volume)
    (e : obvious s (a,b) = true) : TrivialPair (pixels s a) (pixels s b) := by
  simp only [obvious,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at e
  rcases e with rfl|⟨t,c⟩
  · exact .inr ⟨_,reversed s a⟩
  exact .inl (one_step sa t c)

theorem separated_ok (sa : a < 2^s.volume) (sb : b < 2^s.volume)
    (e : separated s (a,b) = true) : ¬ TrivialPair (pixels s a) (pixels s b) := by
  have t (u : ℕ) (hu : u < 2^s.volume) (h : incomparable s.volume u b = true) :
      ¬ Translate (pixels s u) (pixels s b) :=
    incomparable_shift (by rw [encode_pixels hu,encode_pixels sb];exact h) (inside _ _) (inside _ _)
  rw [reverse_alt]
  exact not_or.mpr ⟨t a sa (Bool.and_eq_true _ _ |>.mp e).1,
    t _ marks_small (Bool.and_eq_true _ _ |>.mp e).2⟩

end Diffraction.Atlas
