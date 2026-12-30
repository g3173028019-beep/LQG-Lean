import LQG.Canonical.VarNestedWard
/-! Complete family of selected double-nested tests with M=(ξ·x)^2,
N=L=1, f=1+ξ·x. The same reverse-order zero applies to every ξ.
This probes the full harmonic cubic, not only one tensor component. -/
namespace LQG.Canonical.VarReadout.Third
open Lean.Grind Std Cofactor Reg
variable {R:Type}[Field R][LT R][LE R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
def moment (a:Ray→V R)(xi:V R):R:=four (fun i=>(dot xi (a i))^3)
def quadSymbol(xi a b:V R):R:=2*dot xi a*(dot xi b)^2
theorem tetra_cubic(k:R)(xi:V R):moment (tetra k) xi=24*k^3*xi.x*xi.y*xi.z:=by
  dsimp only [moment,four,tetra,starA,dot,mul];grind
/-- Exact for arbitrary smear direction, common finite-cutoff angular
multiplier. The identity part of the second-frame tensor cancels
because the four parent vectors sum to zero. -/
theorem cubic_sum(k u s t:R)(xi:V R):
   four (fun i=>four (fun j=>quadSymbol xi (tetra k i) (projected k u s t i j)))=
       2*moment (tetra k) xi*(1+t^2*(3*u^2-2*u*s-s^2)):=by
   dsimp only [four,moment,quadSymbol,dot,tetra,starA,projected,mul,plus,reduceCtorEq,ite_true,ite_false];grind

/-- P in the same c_H³ λ³ units; the removable endpoint of this
exact rational function is half *moment*. It measures a homogeneous
cubic for every real ξ, graph-by-graph. -/
theorem cubic_profile(e k u t W P:R)(xi:V R)(proj:3*u=3+e^2)
    (norm:(9+8*(e^2)^2)*t^2=9)(weight:12*W=3+2*e^6+3*e^12)
    (phys:4*P=W*four (fun i=>four (fun j=>quadSymbol xi (tetra k i) (projected k u (e^2) t i j)))):
    6*(9+8*e^4)*P=moment (tetra k) xi*(3+2*e^6+3*e^12)*(9-e^4):=by
   rw [cubic_sum] at phys
   have fact:=tilt_factor (e^2) u t proj norm
   have p:=congrArg (fun x:R=>x*(9+8*(e^2)^2)) phys
   have q:=congrArg (fun x:R=>x*(2*W*moment (tetra k) xi)) fact
   have z:=congrArg (fun x:R=>x*moment (tetra k) xi*(9-e^4)) weight;grind
theorem reverse_germ (p a xi:V R)(h t:R):
  ((1+dot xi p+(h+t)*dot xi a)-(1+dot xi p+h*dot xi a)-
       (1+dot xi p+t*dot xi a)+(1+dot xi p))=0 ∧ dot xi zeroV=0:=by
  unfold dot zeroV;grind
#print axioms cubic_sum
#print axioms cubic_profile
end LQG.Canonical.VarReadout.Third
