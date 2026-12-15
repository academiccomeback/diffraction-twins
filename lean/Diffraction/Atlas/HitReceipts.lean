import Diffraction.Atlas.Book

set_option autoImplicit false
namespace Diffraction.Atlas
open Enumeration.Manifest

/-! Per-row certificates for the upper bounds, distinctness and
post-edit crossing and contact counts on page 25. -/

def survivors : List ℕ :=
  [2, 12, 12, 2, 2, 20, 11, 12, 13, 14, 10, 2, 8, 22, 20, 3, 14, 6, 8, 12, 12, 13, 12, 11] ++
  [11, 11, 13, 10, 12, 12, 12, 13, 13, 14, 14, 13, 11, 13, 11, 15, 12, 13, 13, 13, 11, 11, 11, 12] ++
  [14, 14, 11, 13, 13, 15, 14, 12, 13, 12, 12, 13, 13, 13, 13, 13, 13, 10, 13, 11, 12, 14, 14, 12] ++
  [12, 13, 13, 14, 13, 14, 11, 8, 16, 0, 3, 3, 2, 10, 8, 11, 8, 10, 7, 10, 10, 9, 12, 4] ++
  [2, 4, 11, 12, 13, 14, 10, 12, 12, 11, 13, 10, 10, 11, 13, 12, 14, 15, 14, 16, 9, 11, 13, 13] ++
  [9, 12, 11, 8, 9, 8, 7, 4, 10, 8, 9, 9, 8, 14, 13, 14, 13, 10, 10, 9, 10, 10, 9, 8] ++
  [14, 0, 8, 18, 14, 15, 14, 14, 16, 15, 15, 12, 14, 13, 13, 15, 17, 16, 16, 16, 14, 17, 13, 13] ++
  [14, 11, 13, 13, 13, 13, 13, 13, 14, 13, 13, 13, 13, 14, 4, 13, 15, 8, 11, 10, 15, 14, 13, 14] ++
  [18, 18, 16, 16, 17, 16, 16, 17, 18, 13, 12, 17, 17, 16, 16, 13, 17, 16, 13, 15, 15, 16, 16, 15] ++
  [15, 16, 14, 16, 15, 14, 15, 16, 17, 16, 13, 15, 16, 15, 18, 17, 17, 17, 16, 16, 17, 13, 12, 12] ++
  [13, 14, 8, 8, 10, 10, 10, 16, 16, 16, 16, 16, 14, 14, 14, 16, 8, 4, 14, 14, 10, 14]

def retained (j : ℕ) := survivors[j-1]?.getD 0

def accepted (x : Entry) (p : Pair) := keeps x.s p.1 p.2

def firstTest (x : Entry) (p : Pair) :=
  p.1 ≤ board x.s && p.2 ≤ board x.s && samePower x.s p.1 p.2 &&
    mass x.s.volume (x.a ^^^ p.1) == radius x.id &&
    mass x.s.volume (x.b ^^^ p.2) == radius x.id

def claims (x : Entry) :=
  let l := hits x.id
  let k := radius x.id
  (x.s.volume < 128) && (k == 3 || k == 4 || k == 6) &&
  !l.isEmpty && inOrder l && l.all (firstTest x) &&
  (l.filter (accepted x)).length == retained x.id &&
  ((retained x.id == 0) == (x.id == 82 || x.id == 146))

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem receipt1 : run1.all claims = true := by decide +kernel
theorem receipt13 : run13.all claims = true := by decide +kernel
theorem receipt25 : run25.all claims = true := by decide +kernel
theorem receipt37 : run37.all claims = true := by decide +kernel
theorem receipt49 : run49.all claims = true := by decide +kernel
theorem receipt61 : run61.all claims = true := by decide +kernel
theorem receipt73 : run73.all claims = true := by decide +kernel
theorem receipt85 : run85.all claims = true := by decide +kernel
theorem receipt97 : run97.all claims = true := by decide +kernel
theorem receipt109 : run109.all claims = true := by decide +kernel
theorem receipt121 : run121.all claims = true := by decide +kernel
theorem receipt133 : run133.all claims = true := by decide +kernel
theorem receipt145 : run145.all claims = true := by decide +kernel
theorem receipt157 : run157.all claims = true := by decide +kernel
theorem receipt169 : run169.all claims = true := by decide +kernel
theorem receipt181 : run181.all claims = true := by decide +kernel
theorem receipt193 : run193.all claims = true := by decide +kernel
theorem receipt205 : run205.all claims = true := by decide +kernel
theorem receipt217 : run217.all claims = true := by decide +kernel
theorem receipt229 : run229.all claims = true := by decide +kernel
theorem receipt241 : run241.all claims = true := by decide +kernel
theorem receipt253 : run253.all claims = true := by decide +kernel

private theorem combine {l r : List Entry} (a : l.all claims = true)
    (b : r.all claims = true) : (l ++ r).all claims = true := by
  rw [List.all_append,a,b]; rfl

set_option maxHeartbeats 24000000 in
theorem checked_returns : entries.all claims = true :=
  (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine (combine receipt1 receipt13) receipt25) receipt37) receipt49) receipt61) receipt73) receipt85) receipt97) receipt109) receipt121) receipt133) receipt145) receipt157) receipt169) receipt181) receipt193) receipt205) receipt217) receipt229) receipt241) receipt253)

end Diffraction.Atlas
