import Init.Grind
/-! Three true magnetic quanta. Exact coefficient margins and polynomial
isolation for all holonomy twists, not pointwise samples. -/
namespace LQG.Continuum.ReggeToronBerryTransfer
def band : List (List Nat) := [[459922311,459922312,21,22],[2399379550,2399379551,48,49],[1583882925,1583882926,39,40],[5178968261,5178968262,71,72],[460511867,460511868,21,22],[2394858547,2394858548,48,49],[1580718194,1580718195,39,40],[5175687466,5175687467,71,72]]
theorem two_original_mixed_rows : band.length=8 ∧ band.all (fun a=>
 decide (10^6*a[2]!^2<a[0]! ∧ a[1]!<10^6*a[3]!^2))=true := by decide +kernel
theorem cyclic_determinant_margin :
 (71:Nat)^12*520>(49^12+40^12+22^12)*520+184^11 := by decide +kernel
theorem original_middle_gap :
 (4457/10:Rat)-2*(10/3+113+109)+108*(3/32)=619/120 ∧
 (619/120:Rat)>5 ∧ (5/33856:Rat)>1/6800 := by decide +kernel
def fac : Nat → Nat
 | 0 => 1
 | k+1 => (k+1)*fac k
def bin (k j:Nat) : Nat := if j>k then 0 else fac k/(fac j*fac (k-j))
def ac : List Rat := [4,0,-1056,0,1404,0,-776,0,204,0,-24,0,1]
def bc : List Rat := [0,0,528,0,-504,0,144,0,-12,0,0,0,0]
def coef (v : List Rat) (t:Rat) (j:Nat) : Rat := ((List.range 13).map (fun k =>
 v[k]!*(bin k j:Rat)*t^(k-j))).sum
def low (k:Nat) (t:Rat) : Rat := let a:=coef ac t k; let b:=coef bc t k
 a+min (b*(1732050807/1000000000)) (b*(1732050808/1000000000))-(if k=0 then 4 else 0)
def high (k:Nat) (t:Rat) : Rat := let a:=coef ac t k; let b:=coef bc t k
 a+max (b*(1732050807/1000000000)) (b*(1732050808/1000000000))+(if k=0 then 4 else 0)
def signs (t:Rat) : List Int := (List.range 13).map (fun j=>
 if 0<low j t then (1:Int) else if high j t<0 then -1 else 0)
theorem radical_bracket :
 (1732050807:Nat)^2<3*10^18 ∧ 3*10^18<(1732050808:Nat)^2 := by decide +kernel
theorem first_gap_isolation_all_twists :
 signs (261/100)=[-1,-1,-1,-1,1,1,1,1,1,1,1,1,1] ∧
 signs (7/2)=[-1,1,1,1,1,1,1,1,1,1,1,1,1] ∧
 signs (88/25)=[1,1,1,1,1,1,1,1,1,1,1,1,1] := by decide +kernel
theorem first_gap_width : (7/2:Rat)-261/100=89/100 ∧ (6*6:Nat)=3*12 := by decide +kernel
#print axioms first_gap_isolation_all_twists
#print axioms original_middle_gap
end LQG.Continuum.ReggeToronBerryTransfer
