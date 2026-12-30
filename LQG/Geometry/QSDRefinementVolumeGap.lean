/- Exact spectral and outward-rational certificate for the realized
spin-3/2 coarse volume obstruction. No approximate eigenvectors. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
namespace LQG.Geometry.QSDRefinementVolumeGap
abbrev M := List (List Int)
def ids := List.range 4
def ix (q:M) (i j:Nat) : Int := ((q[i]?.getD [])[j]?).getD 0
def tab (f : Nat → Nat → Int) : M := ids.map (fun i => ids.map (f i))
def mm (a b:M) := tab (fun i j => (ids.map fun k => ix a i k*ix b k j).sum)
def q2 : M := [[30000,0,-96000,0],[0,91440,0,-80640],
 [-19200,0,106800,0],[0,-34560,0,45360]]
def subId (a:M) (c:Int) := tab (fun i j => ix a i j - (if i=j then c else 0))
theorem exact_spectrum :
 mm (subId q2 10800) (subId q2 126000) = tab (fun _ _ => 0) ∧
 16*10800=27*6400 ∧ 16*126000=315*6400 ∧
 (ids.map (fun i => ix q2 i i)).sum=2*(10800+126000) := by decide +kernel
theorem max_bond_square :
 (ix q2 1 3)*(ix q2 3 1)=2786918400 ∧
 (ix q2 0 2)*(ix q2 2 0)=1843200000 ∧
 (ix q2 1 3)*(ix q2 3 1) > (ix q2 0 2)*(ix q2 2 0) := by decide +kernel

-- v=(315/16)^(1/4), m=(27/16)^(1/4), g=sqrt(product)/6400.
-- Bracket each by exact integer inequalities.
theorem root_bounds :
  16*21064^4 < 315*10000^4 ∧ 315*10000^4 < 16*21065^4 ∧
  16*11397^4 < 27*10000^4 ∧ 27*10000^4 < 16*11398^4 ∧
  (8248:Nat)^2 * 6400^2 < 2786918400*1000^2 ∧
  2786918400*1000^2 < 8249^2*6400^2 := by decide +kernel
-- d = g(v-m)/18 is strictly between 0.442 and 0.444.
theorem directed_gap :
 (8248:Nat)*(21064-11398)*1000 > 442*18*1000*10000 ∧
 (8249:Nat)*(21065-11397)*1000 < 444*18*1000*10000 ∧
 (442:Nat)*10000*1000 > 209*21065*1000 ∧
 (444:Nat)*10000*1000 < 211*21064*1000 := by decide +kernel
#print axioms exact_spectrum
#print axioms max_bond_square
#print axioms root_bounds
#print axioms directed_gap
end LQG.Geometry.QSDRefinementVolumeGap
