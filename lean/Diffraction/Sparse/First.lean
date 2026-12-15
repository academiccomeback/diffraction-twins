import Diffraction.Sparse.Sheet

set_option autoImplicit false
noncomputable section
namespace Diffraction.Sparse
open Atlas Optics
open Finset Routing

open Enumeration Enumeration.Manifest Enumeration.Grid


/-! The thirteen possibilities include the clean pair. The optical
return problem itself excludes that pair. -/

set_option maxRecDepth 65536
set_option maxHeartbeats 0

def testFirst (j : ℕ) := confirmed (get 1)
    (codeOf (Returns.paint false (Returns.first j)))
    (codeOf (Returns.paint true (Returns.second j)))

theorem all_first : every testFirst 13 = true := by decide +kernel

theorem forced {E G : Returns.Pattern} (h : (false,E) ∈ Returns.labels 4)
    (g : (true,G) ∈ Returns.labels 4)
    (eq : Returns.reading (false,E) = Returns.reading (true,G)) :
    ∃ j < 13, E = Returns.first j ∧ G = Returns.second j := by
  obtain ⟨d,hd,he,_,caseD⟩ := Returns.restored g
  have e := Returns.unique_inj (Returns.first_mem h) hd (eq.trans he.symm)
  rcases caseD with rfl|⟨j,hj,p,rfl⟩
  · simp at e
  exact ⟨j,hj,congrArg Prod.snd e,congrArg Prod.snd p⟩

theorem first : Covers (get 1) := by
  intro P Q o
  have u : P ⊆ box (dims planar) := o.insideP
  have v : Q ⊆ box (dims planar) := o.insideQ
  have a := legal false u o.first
  have b := legal true v o.second
  have eq := direct_key u v o.same
  obtain ⟨j,hj,p,q⟩ := forced a b (by
    simpa only [Returns.reading,Returns.imageOf,paint] using eq)
  have t := every_iff.mp all_first j hj
  rw [testFirst,← p,← q,restore (encode_lt u),restore (encode_lt v)] at t
  exact confirmation (get_mem _ (by decide)) (by decide +kernel) o t

end Diffraction.Sparse
