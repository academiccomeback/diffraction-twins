import Diffraction.Atlas.Entries

set_option autoImplicit false
namespace Diffraction.Atlas
open Enumeration.Manifest

set_option maxRecDepth 16384
set_option maxHeartbeats 0

theorem graph0 : graphs ⟨5,6,2⟩ = true := by decide +kernel
theorem graph1 : graphs ⟨5,7,2⟩ = true := by decide +kernel
theorem graph2 : graphs ⟨5,11,1⟩ = true := by decide +kernel
theorem graph3 : graphs ⟨6,4,3⟩ = true := by decide +kernel
theorem graph4 : graphs ⟨6,5,2⟩ = true := by decide +kernel
theorem graph5 : graphs ⟨6,6,2⟩ = true := by decide +kernel
theorem graph6 : graphs ⟨6,9,1⟩ = true := by decide +kernel
theorem graph7 : graphs ⟨7,5,2⟩ = true := by decide +kernel
theorem graph8 : graphs ⟨8,3,3⟩ = true := by decide +kernel
theorem graph9 : graphs ⟨8,4,2⟩ = true := by decide +kernel
theorem graph10 : graphs ⟨9,4,2⟩ = true := by decide +kernel
theorem graph11 : graphs ⟨10,3,2⟩ = true := by decide +kernel
theorem graph12 : graphs ⟨11,3,2⟩ = true := by decide +kernel
theorem graph13 : graphs ⟨12,3,2⟩ = true := by decide +kernel

theorem checked_shapes : shapes.all graphs = true := by
  simp only [shapes, List.all_cons, List.all_nil, Bool.and_self, graph0, graph1, graph2, graph3, graph4, graph5, graph6, graph7, graph8, graph9, graph10, graph11, graph12, graph13]

theorem shape_check : entries.all (fun x => shapes.contains x.s) = true := by decide +kernel

theorem ok_run1 : run1.all Entry.evidence = true := by decide +kernel
theorem ok_run13 : run13.all Entry.evidence = true := by decide +kernel
theorem ok_run25 : run25.all Entry.evidence = true := by decide +kernel
theorem ok_run37 : run37.all Entry.evidence = true := by decide +kernel
theorem ok_run49 : run49.all Entry.evidence = true := by decide +kernel
theorem ok_run61 : run61.all Entry.evidence = true := by decide +kernel
theorem ok_run73 : run73.all Entry.evidence = true := by decide +kernel
theorem ok_run85 : run85.all Entry.evidence = true := by decide +kernel
theorem ok_run97 : run97.all Entry.evidence = true := by decide +kernel
theorem ok_run109 : run109.all Entry.evidence = true := by decide +kernel
theorem ok_run121 : run121.all Entry.evidence = true := by decide +kernel
theorem ok_run133 : run133.all Entry.evidence = true := by decide +kernel
theorem ok_run145 : run145.all Entry.evidence = true := by decide +kernel
theorem ok_run157 : run157.all Entry.evidence = true := by decide +kernel
theorem ok_run169 : run169.all Entry.evidence = true := by decide +kernel
theorem ok_run181 : run181.all Entry.evidence = true := by decide +kernel
theorem ok_run193 : run193.all Entry.evidence = true := by decide +kernel
theorem ok_run205 : run205.all Entry.evidence = true := by decide +kernel
theorem ok_run217 : run217.all Entry.evidence = true := by decide +kernel
theorem ok_run229 : run229.all Entry.evidence = true := by decide +kernel
theorem ok_run241 : run241.all Entry.evidence = true := by decide +kernel
theorem ok_run253 : run253.all Entry.evidence = true := by decide +kernel

private theorem append_checked {a b : List Entry}
    (u : a.all Entry.evidence = true) (v : b.all Entry.evidence = true) :
    (a ++ b).all Entry.evidence = true := by
  rw [List.all_append,u,v]
  rfl

set_option maxHeartbeats 24000000 in
theorem checked_entries : entries.all Entry.evidence = true :=
  (append_checked (append_checked (append_checked (append_checked (append_checked (append_checked (append_checked (append_checked (append_checked (append_checked (append_checked (append_checked (append_checked (append_checked (append_checked (append_checked (append_checked (append_checked (append_checked (append_checked (append_checked ok_run1 ok_run13) ok_run25) ok_run37) ok_run49) ok_run61) ok_run73) ok_run85) ok_run97) ok_run109) ok_run121) ok_run133) ok_run145) ok_run157) ok_run169) ok_run181) ok_run193) ok_run205) ok_run217) ok_run229) ok_run241) ok_run253)

end Diffraction.Atlas
