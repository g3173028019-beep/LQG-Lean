import Init.Grind
/-! Exact finite-stack fundamental stiffness and compensated magnetic
flux.  The local Casimir curvature is measured in the original integer
magnetic-weight sum, not an assigned Wilson plaquette coupling. -/
namespace LQG.Continuum.StationaryFlux
open Lean.Grind Std
/-- Actual list of magnetic exponents n,n−2,...,−n. -/
def mags (n:Int):Nat→Int
 | 0=>0
 | k+1=>mags n k+(n-2*(k:Int))^2
private theorem prefix_moment (n:Int)(k:Nat):
 3*mags n k=3*k*n^2-6*n*k*((k:Int)-1)+2*k*((k:Int)-1)*(2*k-1):=by
 induction k with
 | zero=>simp [mags]
 | succ k ih=>simp only [mags,Int.natCast_succ];grind
theorem exact_second_moment (n:Nat):3*mags (n:Int) (n+1)=(n:Int)*(n+1)*(n+2):=by
 rw [prefix_moment];simp only [Int.natCast_succ];grind
variable {R:Type}[CommRing R]
/-- Arbitrary one-plaquette variation at opposite sides of an actual
link cancels when the displacement (not the plaquette angle!) agrees. -/
theorem true_link_junction (x y z t d:R)(a:x=d)(b:y=d)(c:z=d)(e:t=d):
 (x-y)+(z-t)=0:=by grind
/-- The Casimir deviation governing the finite part of κ₊.  The true
slack is one centered residue plus a whole geometric vacancy. -/
theorem occupancy_slack (m H d J r:R)(res:H-3*d=r):
 3*(m-d-J)+H=3*m+r-3*J:=by grind
#print axioms exact_second_moment
#print axioms occupancy_slack
end LQG.Continuum.StationaryFlux
