import Diffraction.Twelfth.Exact

set_option autoImplicit false
namespace Diffraction.Twelfth
open Enumeration.Manifest Enumeration.Grid Recovery Finset
open scoped Real

/-! The detectors sample the same mask at (p/12,q/12,0).
The channel number is p + 12q. Label 0 merges the pristine pair.
Labels 1..54 and 55..108 toggle the indicated cell on sides A and B. -/

def frame : Shape := ⟨6,9,1⟩

noncomputable def frequency (c : ℕ) : Frequency Axis :=
  ![(↑(c%12):ℝ)/12,(↑(c/12):ℝ)/12,0]

def phaseIndex (c i : ℕ) := c%12 * (i%6) + c/12 * (i/6%9)
def unit (c i : ℕ) := turn (phaseIndex c i % 12)

theorem unit_phase (c i : ℕ) :
    phasor (frequency c) (voxel frame i) = amplitude (unit c i) := by
  rw [unit,amplitude_mod,phasor,zeta,root,← Complex.exp_nat_mul]
  apply congrArg Complex.exp
  rw [Fin.sum_univ_three,show frequency c 2 = 0 by rfl]
  simp only [voxel,frame,frequency,Matrix.cons_val_zero,Matrix.cons_val_one,
    xyz_x,xyz_y,phaseIndex]
  simp only [Complex.ofReal_zero,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_ofNat,
    Int.cast_natCast,Nat.cast_add,Nat.cast_mul]
  ring

def raw (c m : ℕ) : Amp :=
  ∑ i ∈ (range frame.volume).filter (fun i => m.testBit i = true), unit c i

theorem sum_amp (f : ℕ → Amp) (s : Finset ℕ) :
    ∑ i ∈ s, amplitude (f i) = amplitude (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => apply Complex.ext <;> simp [amplitude]
  | insert i s hi ih => rw [sum_insert hi,sum_insert hi,ih,amplitude_add]

theorem clean_amplitude (c m : ℕ) :
    evaluate (frequency c) (sites (pixels frame m)) = amplitude (raw c m) := by
  rw [evaluate_sites,pixels,sum_image (Levels.voxel_injective frame).injOn]
  simp only [bit_iff,unit_phase,raw,sum_amp]

def flip (c m i : ℕ) (p : Amp) : Amp :=
  p + if m.testBit i then -(unit c i) else unit c i

theorem flip_amplitude (c m i : ℕ) (hi : i < frame.volume) :
    evaluate (frequency c) (toggle (sites (pixels frame m)) (voxel frame i)) =
    amplitude (flip c m i (raw c m)) := by
  rw [flip,toggle,map_add,clean_amplitude,evaluate_single,unit_phase,amplitude_add]
  simp only [editSign,sites_coeff]
  by_cases hv : m.testBit i = true
  · rw [if_pos ((voxel_pixels hi).mpr hv),if_pos hv,amplitude_neg]
    norm_num
  rw [if_neg (mt (voxel_pixels hi).mp hv),if_neg hv]
  norm_num

def code (c : ℕ) (a b : Amp) (t : ℕ) : Level :=
  if t = 0 then squared a else
  if t ≤ 54 then squared (flip c pa (t-1) a)
  else squared (flip c pb (t-55) b)

noncomputable def label (t : ℕ) : Recovery.Mask Axis :=
  if t = 0 then sites (pixels frame pa) else
  if t ≤ 54 then toggle (sites (pixels frame pa)) (voxel frame (t-1))
  else toggle (sites (pixels frame pb)) (voxel frame (t-55))

noncomputable def reading (c t : ℕ) := power (label t) (frequency c)

theorem reading_eq {c t : ℕ} (ht : t < 109) :
    reading c t = value (code c (raw c pa) (raw c pb) t) := by
  unfold reading label code power
  split
  · rw [clean_amplitude,norm_amplitude]
  split
  · rw [flip_amplitude _ _ _ (by change t-1 < 54; omega),norm_amplitude]
  rw [flip_amplitude _ _ _ (by change t-55 < 54; omega),norm_amplitude]

end Diffraction.Twelfth
