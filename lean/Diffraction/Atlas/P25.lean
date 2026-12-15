import Diffraction.Atlas.P25Extra

/-! Page 25. Exact counts with the two contacts required to match after
editing. The clean pair is excluded. The circuit agreement gives both
orders of the failure of the constrained test through eight edits.
The imported exclusion146 extends the lower bound through nine. -/
set_option autoImplicit false
noncomputable section
namespace Diffraction.Atlas
open Routing Enumeration Enumeration.Manifest Enumeration.Grid P25
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

namespace P25
theorem copies82 :
    ways ex82.s ex82.a ex82.b (groups ex82.s 0) 8 8 = 12870 := by decide +kernel
theorem reflected82 :
    ways ex82.s ex82.a (reverseBits ex82.s ex82.b)
      (groups ex82.s (boundary ex82.s)) 8 8 = 251272 := by decide +kernel
theorem both82 :
    ways ex82.s ex82.a ex82.b (groups ex82.s (board ex82.s)) 8 8 = 0 := by decide +kernel

theorem copies146 :
    ways ex146.s ex146.a ex146.b (groups ex146.s 0) 8 8 = 208494 := by decide +kernel
theorem reflected146 :
    ways ex146.s ex146.a (reverseBits ex146.s ex146.b)
      (groups ex146.s (boundary ex146.s)) 8 8 = 0 := by decide +kernel
theorem both146 :
    ways ex146.s ex146.a ex146.b (groups ex146.s (board ex146.s)) 8 8 = 0 := by decide +kernel
end P25

variable {x : Entry} {A B : Routing.Mask Axis}

theorem matched82 (hx : x ∈ entries) (i : x.id = 82) : (matchedReturns x 8).ncard = 264144 := by
  have v := all_verified hx
  rw [eq82 hx i] at v ⊢
  have eq := class_counts v 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [copies82,reflected82,both82,sporadic82 v] at eq
  omega

theorem matched146 (hx : x ∈ entries) (i : x.id = 146) : (matchedReturns x 8).ncard = 208494 := by
  have v := all_verified hx
  rw [eq146 hx i] at v ⊢
  have eq := class_counts v 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [copies146,reflected146,both146,sporadic146 v] at eq
  omega

theorem matchedStates (hx : x ∈ entries) (i : x.id = 82 ∨ x.id = 146)
    (h : (A,B) ∈ matchedReturns x 8) :
    Cross 0 Face (dims x.s) A ↔ Cross 0 Face (dims x.s) B := by
  rcases i with i | i
  · rw [eq82 hx i] at h ⊢
    exact circuit hard82 graph82 agree82 h (end82 h.1 h.2)
  · rw [eq146 hx i] at h ⊢
    exact circuit hard146eight graph146 agree146 h (end146 h.1 h.2)

end Diffraction.Atlas
