import Diffraction.Concrete
import Diffraction.Recovery.ContinuumFamily
import Diffraction.Recovery.MeshEnergy

/-!
# Matching the certified media to the masks

The strip and plane masks use the exact packed integers from the finite
witnesses. The larger examples use the boards of Theorem 3. The smaller
strip uses the half-turn of the one-period member of that family.
-/

set_option autoImplicit false
noncomputable section
namespace Diffraction.Continuum.Check
open Finset

def repeaterA : ℕ := 0xa1428a2850a28a1428afffffffffffffffffffc64c993193264c64c993
def repeaterB : ℕ := 0x8102082040820810208ddbb77776edddddbb775f7efdf7dfbf7df7efdf

def longA : ℕ :=
  0x142850a142850a1428a2850a142850a142851450a142850a142850a2bfffffffffffffffffffffffffffffffffffffffffffffffffffffffe3264c993264c993264c64c993264c993264c98c993264c993264c993
def longB : ℕ :=
  0x10204081020408102082040810204081020410408102040810204082376eddbb76eddbb76eeeeddbb76eddbb76edddddbb76eddbb76eddbbafbf7efdfbf7efdfbf7df7efdfbf7efdfbf7efbefdfbf7efdfbf7efdf

def encodes (w h k : ℕ) (P : Barrier.Board) : Prop :=
  ∀ i : Fin w, ∀ j : Fin h, k.testBit (j.val*w+i.val) = true ↔ P i.val j.val

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512

theorem strip_masks :
    encodes 12 3 ra (fun i j => Repeater.live 1 1 (11-i) (2-j)) ∧
    encodes 12 3 rb (fun i j => Repeater.dead 1 1 (11-i) (2-j)) := by
  unfold encodes Repeater.live Repeater.dead
  constructor <;> decide +kernel

theorem repeater_masks :
    encodes 26 9 repeaterA (Repeater.live 3 3) ∧
    encodes 26 9 repeaterB (Repeater.dead 3 3) := by
  unfold encodes Repeater.live Repeater.dead
  constructor <;> decide +kernel

theorem long_masks :
    encodes 75 9 longA (Repeater.live 3 10) ∧
    encodes 75 9 longB (Repeater.dead 3 10) := by
  unfold encodes Repeater.live Repeater.dead
  constructor <;> decide +kernel

variable {w h mask den r s a b : ℕ} {P : Barrier.Board}

theorem conductance_congr {σ τ : Conductivity} (he : ∀ i < w, ∀ j < h, σ i j = τ i j) :
    conductance w h σ = conductance w h τ := by
  have hz : energy w h σ = energy w h τ := by
    funext u
    exact sum_congr rfl fun j hj => sum_congr rfl fun i hi =>
      congrArg (fun x => x * cellEnergy u i j) (he i (mem_range.mp hi) j (mem_range.mp hj))
  rw [conductance,conductance,hz]

theorem encodes_conductance (hk : encodes w h mask P) (den : ℕ) :
    conductance w h (medium w mask den) = conductance w h (material P (1/den)) := by
  apply conductance_congr
  intro i hi j hj
  have he : mask.testBit (j*w+i) = true ↔ P i j := hk ⟨i,hi⟩ ⟨j,hj⟩
  by_cases hp : P i j
  · simp [medium,material,hp,he.mpr hp]
  · simp [medium,material,hp,mt he.mp hp]

theorem family_ratio (ha : encodes (7*s+5) (3*r) a (Repeater.live r s))
    (hb : encodes (7*s+5) (3*r) b (Repeater.dead r s)) (den : ℕ) :
    ratio (7*s+5) (3*r) a b den =
      conductanceA r s (1/den) / conductanceB r s (1/den) := by
  rw [ratio,encodes_conductance ha,encodes_conductance hb,conductanceA,conductanceB,
    Family.board_A,Family.board_B]

theorem repeater_ratio (den : ℕ) :
    ratio 26 9 repeaterA repeaterB den =
      conductanceA 3 3 (1/den) / conductanceB 3 3 (1/den) :=
  family_ratio (r := 3) (s := 3) repeater_masks.1 repeater_masks.2 den

theorem long_ratio (den : ℕ) :
    ratio 75 9 longA longB den =
      conductanceA 3 10 (1/den) / conductanceB 3 10 (1/den) :=
  family_ratio (r := 3) (s := 10) long_masks.1 long_masks.2 den

end Diffraction.Continuum.Check
