/- Exact finite ingredients for the unbounded AL-volume domain failure
under the bounded, genuine spin-changing Wilson multiplier:
the odd/even Gauss dimensions, branch weight at pair-zero, and
Wallis-product rational estimates for the old zero mode. The
global direct-sum domain and asymptotic estimate are analytic. -/
namespace LQG.Geometry.QSDPhysicalVolumeWilsonDomain
open Lean.Grind
theorem even_after_step (j:Nat) :
 (2*j+1)%2=1 ∧ (2*j)%2=0 := by omega
-- d=2j+1: whole-cycle all-down projection at r=0 has probability 1,
-- because the local normalized branch factor is
-- (d(d−1)-r(r+1))/(d(d−1)).
theorem pair_zero_branch (j:Int) :
 (2*j+1)*(2*j)-(0:Int)*(0+1)=(2*j+1)*(2*j) := by grind
theorem wallis_up_identity (k:Int) :
 (2*k)^2*k-(2*k-1)^2*(k+1)=3*k-1 := by grind
theorem inverse_wallis_identity (k:Int) :
 k*(2*k-1)^2-(k-1)*(2*k)^2=k := by grind
theorem wallis_up (k:Int) (h:1≤k) :
 (2*k-1)^2*(k+1)≤(2*k)^2*k := by
 have q := wallis_up_identity k
 omega
theorem inverse_wallis (k:Int) (h:1≤k) :
 (k-1)*(2*k)^2≤k*(2*k-1)^2 := by
 have q := inverse_wallis_identity k
 omega
-- Exact harmonic partial fraction controlling the normalized zero-mode
-- sum (after universal constant bounds on the finite product).
theorem harmonic_partial_fraction (j p:Int) :
 (j-p+1)+(p+1)=j+2 := by grind
-- The true signed cubic Jacobi bond has squared numerator r^4
-- (a²−r²)(b²−r²). Old equal integer j: both a=b=2j+1.
-- Both reduced cycle edges have spin j−1/2; then a=2j,b=2j+1.
def oldBondNumer (j r:Int) := r^4*((2*j+1)^2-r^2)^2
def downBondNumer (j r:Int) := r^4*((2*j)^2-r^2)*((2*j+1)^2-r^2)
theorem example_bonds :
 oldBondNumer 2 1=576 ∧ oldBondNumer 2 4=20736 ∧
 downBondNumer 2 1=360 ∧ downBondNumer 2 3=9072 ∧
 downBondNumer 2 4=0 := by decide +kernel
#print axioms even_after_step
#print axioms wallis_up
#print axioms inverse_wallis
#print axioms example_bonds
end LQG.Geometry.QSDPhysicalVolumeWilsonDomain
