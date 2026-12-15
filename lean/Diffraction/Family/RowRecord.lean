import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Row multiplicities in the three-row strip search. The number of possible
pairs of lists is checked from the formulas including parity-impossible cases.
For the DFS instrumentation we check the recorded table and its sums. -/
set_option autoImplicit false
set_option Elab.async false
namespace Diffraction.Family.RowRecord

abbrev Hist := List ℕ × List ℕ

def columns (w g e a c k j : ℕ) : Hist :=
  let m := a+c
  let l := w-m-2*g
  let n := e-g-k-j
  ([w-m+g+k,a-g-k,c-g-k,g+k],[g,l-j,k,m-2*k-n,j,g,n,k])

/-- The nonnegativity conditions are written without truncated lower bounds. -/
def profiles (w g : ℕ) : Set Hist := {p | ∃ e a c k j : ℕ,
  g ≤ e ∧ 2*e ≤ w ∧ 0 < a ∧ a < w ∧ a*c = e*(w-e) ∧
  g+k ≤ a ∧ g+k ≤ c ∧ g+k+j ≤ e ∧ e+2*k ≤ a+c+g+k+j ∧
  a+c+2*g+j ≤ w ∧ p = columns w g e a c k j}

private def candidates (w g : ℕ) : List Hist :=
  (List.range (w/2+1)).flatMap fun e =>
    if g ≤ e ∧ 4*e*(w-e) ≤ (w-2*g)^2 then (List.range w).flatMap fun a =>
      let t := e*(w-e)
      let c := t/a
      if 0 < a ∧ t%a = 0 ∧ a+c+2*g ≤ w then
        (List.range (e+1)).flatMap fun k =>
          if g+k ≤ a ∧ g+k ≤ c then
            (List.range (e+1)).flatMap fun j =>
              if g+k+j ≤ e ∧ e+2*k ≤ a+c+g+k+j ∧ a+c+2*g+j ≤ w then
                [columns w g e a c k j]
              else []
          else []
      else []
    else []

private theorem keep {α : Type} {x : α} {p : Prop} [Decidable p] {l : List α} :
    (x ∈ if p then l else []) ↔ p ∧ x ∈ l := by
  by_cases h : p <;> simp [h]

theorem candidate_set (w g : ℕ) :
    (↑(candidates w g).toFinset : Set Hist) = profiles w g := by
  ext p
  simp only [Set.mem_ofPred_eq,profiles,Finset.mem_coe,List.mem_toFinset,candidates,
    List.mem_flatMap,List.mem_range,keep,List.mem_singleton]
  constructor
  · rintro ⟨e,ew,⟨eg,_⟩,a,aw,⟨ha,hd,_⟩,k,_,⟨ka,kc⟩,j,_,⟨je,ej,jw⟩,hp⟩
    refine ⟨e,a,e*(w-e)/a,k,j,eg,by omega,ha,aw,?_,ka,kc,je,ej,jw,hp⟩
    exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd)
  · rintro ⟨e,a,c,k,j,eg,ew,ha,aw,ac,ka,kc,je,ej,jw,hp⟩
    have dv : e*(w-e)/a = c := by rw [← ac,Nat.mul_div_cancel_left _ ha]
    have hd : e*(w-e)%a = 0 := Nat.mod_eq_zero_of_dvd ⟨c,ac.symm⟩
    have sq : 4*e*(w-e) ≤ (w-2*g)^2 := by
      calc
        4*e*(w-e) = 4*a*c := by rw [Nat.mul_assoc,Nat.mul_assoc,ac]
        _ ≤ (a+c)^2 := four_mul_le_sq_add a c
        _ ≤ (w-2*g)^2 := Nat.pow_le_pow_left (by omega) _
    refine ⟨e,by omega,⟨eg,sq⟩,a,aw,⟨ha,hd,by omega⟩,k,by omega,⟨ka,by omega⟩,j,
      by omega,⟨je,by omega,by omega⟩,?_⟩
    rw [dv,hp]

private def size (w g : ℕ) : ℕ := (candidates w g).toFinset.card

theorem size_eq (w g : ℕ) : size w g = (profiles w g).ncard := by
  rw [← candidate_set,Set.ncard_coe_finset]
  rfl

structure Record where
  w : ℕ
  g : ℕ
  count : ℕ
  visits : ℕ
  leaves : ℕ
  hits : ℕ

private def batch0 : List Record := [
  ⟨7,1,2,5,0,0⟩,
  ⟨8,1,0,0,0,0⟩,
  ⟨9,1,2,17,0,0⟩,
  ⟨10,1,3,132,0,0⟩,
  ⟨11,1,6,530,6,0⟩,
  ⟨12,1,6,860,18,2⟩]

private def batch1 : List Record := [
  ⟨13,2,0,0,0,0⟩,
  ⟨14,2,2,38,0,0⟩,
  ⟨15,2,0,0,0,0⟩,
  ⟨16,2,2,146,0,0⟩,
  ⟨17,2,8,1729,0,0⟩,
  ⟨18,2,6,4266,0,0⟩]

private def batch2 : List Record := [
  ⟨19,2,6,5752,6,2⟩,
  ⟨19,3,0,0,0,0⟩,
  ⟨20,3,0,0,0,0⟩,
  ⟨21,3,2,177,0,0⟩,
  ⟨22,3,0,0,0,0⟩,
  ⟨23,3,4,1613,0,0⟩]

private def batch3 : List Record := [
  ⟨24,3,6,7289,0,0⟩,
  ⟨25,3,6,27150,0,0⟩,
  ⟨26,3,6,34187,6,2⟩,
  ⟨25,4,0,0,0,0⟩,
  ⟨26,4,0,0,0,0⟩,
  ⟨27,4,0,0,0,0⟩]

private def batch4 : List Record := [
  ⟨28,4,2,936,0,0⟩,
  ⟨29,4,1,479,0,0⟩,
  ⟨30,4,2,5396,0,0⟩,
  ⟨31,4,6,36188,0,0⟩,
  ⟨32,4,8,224634,0,0⟩,
  ⟨33,4,6,200330,2,2⟩]

private def batch5 : List Record := [
  ⟨31,5,0,0,0,0⟩,
  ⟨32,5,0,0,0,0⟩,
  ⟨33,5,0,0,0,0⟩,
  ⟨34,5,0,0,0,0⟩,
  ⟨35,5,2,4743,0,0⟩,
  ⟨36,5,0,0,0,0⟩]

private def batch6 : List Record := [
  ⟨37,5,2,31583,0,0⟩,
  ⟨38,5,6,202602,0,0⟩,
  ⟨39,5,6,998760,0,0⟩,
  ⟨40,5,6,1297195,2,2⟩,
  ⟨37,6,0,0,0,0⟩,
  ⟨38,6,0,0,0,0⟩]

private def batch7 : List Record := [
  ⟨39,6,0,0,0,0⟩,
  ⟨40,6,0,0,0,0⟩,
  ⟨41,6,2,2050,0,0⟩,
  ⟨42,6,2,24832,0,0⟩,
  ⟨43,6,0,0,0,0⟩,
  ⟨44,6,2,183440,0,0⟩]

private def batch8 : List Record := [
  ⟨45,6,6,1153681,0,0⟩,
  ⟨46,6,10,8028139,0,0⟩,
  ⟨47,6,6,8284794,2,2⟩,
  ⟨43,7,0,0,0,0⟩,
  ⟨44,7,0,0,0,0⟩,
  ⟨45,7,0,0,0,0⟩]

private def batch9 : List Record := [
  ⟨46,7,0,0,0,0⟩,
  ⟨47,7,0,0,0,0⟩,
  ⟨48,7,0,0,0,0⟩,
  ⟨49,7,2,129125,0,0⟩,
  ⟨50,7,0,0,0,0⟩,
  ⟨51,7,2,1054691,0,0⟩]

private def batch10 : List Record := [
  ⟨52,7,6,6691613,0,0⟩,
  ⟨53,7,12,39575252,0,0⟩,
  ⟨54,7,6,53290850,2,2⟩,
  ⟨49,8,0,0,0,0⟩,
  ⟨50,8,0,0,0,0⟩,
  ⟨51,8,0,0,0,0⟩]

private def batch11 : List Record := [
  ⟨52,8,0,0,0,0⟩,
  ⟨53,8,0,0,0,0⟩,
  ⟨54,8,0,0,0,0⟩,
  ⟨55,8,0,0,0,0⟩,
  ⟨56,8,2,675629,0,0⟩,
  ⟨57,8,0,0,0,0⟩]

private def batch12 : List Record := [
  ⟨58,8,5,7266229,0,0⟩,
  ⟨59,8,6,38738741,0,0⟩,
  ⟨60,8,6,205611859,0,0⟩,
  ⟨61,8,6,336774899,2,2⟩,
  ⟨55,9,0,0,0,0⟩,
  ⟨56,9,0,0,0,0⟩]

private def batch13 : List Record := [
  ⟨57,9,0,0,0,0⟩,
  ⟨58,9,0,0,0,0⟩,
  ⟨59,9,0,0,0,0⟩,
  ⟨60,9,0,0,0,0⟩,
  ⟨61,9,0,0,0,0⟩,
  ⟨62,9,0,0,0,0⟩]

private def batch14 : List Record := [
  ⟨63,9,2,3529448,0,0⟩,
  ⟨64,9,0,0,0,0⟩,
  ⟨65,9,8,49456978,0,0⟩,
  ⟨66,9,6,223843173,0,0⟩,
  ⟨67,9,6,1196089759,0,0⟩,
  ⟨68,9,6,2112042642,2,2⟩]

private def batch15 : List Record := [
  ⟨61,10,0,0,0,0⟩,
  ⟨62,10,0,0,0,0⟩,
  ⟨63,10,0,0,0,0⟩,
  ⟨64,10,0,0,0,0⟩,
  ⟨65,10,0,0,0,0⟩,
  ⟨66,10,0,0,0,0⟩]

private def batch16 : List Record := [
  ⟨67,10,0,0,0,0⟩,
  ⟨68,10,0,0,0,0⟩,
  ⟨69,10,0,0,0,0⟩,
  ⟨70,10,4,20232981,0,0⟩,
  ⟨71,10,0,0,0,0⟩,
  ⟨72,10,2,191909695,0,0⟩]

private def batch17 : List Record := [
  ⟨73,10,8,1700752446,0,0⟩,
  ⟨74,10,6,6912673773,0,0⟩,
  ⟨75,10,14,14445101768,2,2⟩,
  ⟨67,11,0,0,0,0⟩,
  ⟨68,11,0,0,0,0⟩,
  ⟨69,11,0,0,0,0⟩]

private def batch18 : List Record := [
  ⟨70,11,0,0,0,0⟩,
  ⟨71,11,0,0,0,0⟩,
  ⟨72,11,0,0,0,0⟩,
  ⟨73,11,0,0,0,0⟩,
  ⟨74,11,0,0,0,0⟩,
  ⟨75,11,0,0,0,0⟩]

private def batch19 : List Record := [
  ⟨76,11,0,0,0,0⟩,
  ⟨77,11,2,96409313,0,0⟩,
  ⟨78,11,0,0,0,0⟩,
  ⟨79,11,2,1074316363,0,0⟩,
  ⟨80,11,6,7383057586,0,0⟩,
  ⟨81,11,6,39750593348,0,0⟩]

private def batch20 : List Record := [
  ⟨82,11,12,83921862183,2,2⟩]

/-- `rowcheck` lines in `results/three_rows.txt` and `results/three_more.txt`,
ordered by gap and width. -/
def recorded : List Record :=
  batch0 ++
  batch1 ++
  batch2 ++
  batch3 ++
  batch4 ++
  batch5 ++
  batch6 ++
  batch7 ++
  batch8 ++
  batch9 ++
  batch10 ++
  batch11 ++
  batch12 ++
  batch13 ++
  batch14 ++
  batch15 ++
  batch16 ++
  batch17 ++
  batch18 ++
  batch19 ++
  batch20

def requested : List (ℕ × ℕ) :=
  (List.range 11).flatMap fun t =>
    let g := t+1
    (List.range (g+5)).map fun j => (6*g+1+j,g)

theorem mem_requested {w g : ℕ} :
    (w,g) ∈ requested ↔ 1 ≤ g ∧ g ≤ 11 ∧ 6*g < w ∧ w ≤ 7*g+5 := by
  simp only [requested,List.mem_flatMap,List.mem_range,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨t,_,j,_,eq,gt⟩
    omega
  · rintro ⟨_,_,_,_⟩
    exact ⟨g-1,by omega,w-(6*g+1),by omega,by omega,by omega⟩

set_option maxRecDepth 6000
set_option maxHeartbeats 0

theorem coverage : recorded.map (fun r => (r.w,r.g)) = requested ∧
    requested.Nodup ∧ requested.length = 121 := by decide +kernel

theorem instrumentation :
    (recorded.map Record.count).sum = 285 ∧
    (recorded.map Record.visits).sum = 159792444017 ∧
    (recorded.map Record.leaves).sum = 52 ∧
    (recorded.map Record.hits).sum = 22 ∧
    recorded.all (fun r => r.hits == if r.w = 7*r.g+5 then 2 else 0) := by
  decide +kernel

private def correct (r : Record) := size r.w r.g == r.count

private theorem check0 : batch0.all correct := by decide +kernel
private theorem check1 : batch1.all correct := by decide +kernel
private theorem check2 : batch2.all correct := by decide +kernel
private theorem check3 : batch3.all correct := by decide +kernel
private theorem check4 : batch4.all correct := by decide +kernel
private theorem check5 : batch5.all correct := by decide +kernel
private theorem check6 : batch6.all correct := by decide +kernel
private theorem check7 : batch7.all correct := by decide +kernel
private theorem check8 : batch8.all correct := by decide +kernel
private theorem check9 : batch9.all correct := by decide +kernel
private theorem check10 : batch10.all correct := by decide +kernel
private theorem check11 : batch11.all correct := by decide +kernel
private theorem check12 : batch12.all correct := by decide +kernel
private theorem check13 : batch13.all correct := by decide +kernel
private theorem check14 : batch14.all correct := by decide +kernel
private theorem check15 : batch15.all correct := by decide +kernel
private theorem check16 : batch16.all correct := by decide +kernel
private theorem check17 : batch17.all correct := by decide +kernel
private theorem check18 : batch18.all correct := by decide +kernel
private theorem check19 : batch19.all correct := by decide +kernel
private theorem check20 : batch20.all correct := by decide +kernel

private theorem checkAppend {l r : List Record} (h : l.all correct) (k : r.all correct) :
    (l ++ r).all correct := by
  rw [List.all_append,h,k]
  rfl

private theorem check : recorded.all correct :=
  (checkAppend (checkAppend (checkAppend (checkAppend (checkAppend (checkAppend (checkAppend (checkAppend (checkAppend (checkAppend (checkAppend (checkAppend (checkAppend (checkAppend (checkAppend (checkAppend (checkAppend (checkAppend (checkAppend (checkAppend check0 check1) check2) check3) check4) check5) check6) check7) check8) check9) check10) check11) check12) check13) check14) check15) check16) check17) check18) check19) check20)

theorem record_exact (r : Record) (hr : r ∈ recorded) :
    (profiles r.w r.g).ncard = r.count := by
  rw [← size_eq]
  exact eq_of_beq (List.all_eq_true.mp check r hr)

theorem profile_count :
    (requested.map fun z => (profiles z.1 z.2).ncard).sum = 285 := by
  rw [← coverage.1,List.map_map]
  refine Eq.trans (congrArg List.sum ?_) instrumentation.1
  apply List.map_congr_left
  intro r hr
  exact record_exact r hr

end Diffraction.Family.RowRecord
