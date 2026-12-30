import LQG.Canonical.VarThirdConstraint
/-! Exact OUTER-cutoff profile on the original projected regular tetra.
The second pair of Hamiltonian limits (or the electric-shift limit)
has already been taken on each actual first child. We do not assume
invariance of the operator domain under arbitrary third products. -/
namespace LQG.Canonical.VarReadout.Third
open Lean.Grind Std Cofactor
variable {R:Type}[Field R][LT R][LE R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
def tetra(k:R)(i:Ray):V R:=mul k (starA i)
def projected(k u s t:R)(i j:Ray):V R:=
    if i=j then tetra k i else mul t (plus (mul u (tetra k i)) (mul s (tetra k j)))
/-- Actual squared-direction sum, PRIOR to taking the outer limit.
u=1+s/3, s=ε², t the reciprocal length. Keeping these separate
exhibits cancellation of the first-order transverse tilts. -/
theorem raw_sum (k u s t:R):
    four (fun i=>four (fun j=>symbol (tetra k i) (projected k u s t i j)))=
     8*k^3*(1+t^2*(3*u^2-2*u*s-s^2)):=by
    dsimp only [four,symbol,tetra,projected,starA,mul,plus,reduceCtorEq,ite_true,ite_false];grind

theorem tilt_factor(s u t:R)(projection:3*u=3+s)(norm:(9+8*s^2)*t^2=9):
    (9+8*s^2)*(1+t^2*(3*u^2-2*u*s-s^2))=4*(9-s^2):=by
   have p:=congrArg (fun z:R=>z^2) projection
   have q:=congrArg (fun z:R=>z*s) projection
   have co:3*(3*u^2-2*u*s-s^2)=9-4*s^2:=by grind
   have x:=congrArg (fun z:R=>z*(3*(3*u^2-2*u*s-s^2))) norm
   grind

/-- P is the actual real third insertion divided by c_H³λ³. The
genuine outer weight W is min/max squared distance from radii
rε², ε², ε⁸, i.e. (1+2ε⁶/3+ε¹²)/4, on all six ordered triples. -/
theorem exact_profile (e k u t W P:R)(proj:3*u=3+e^2)
   (norm:(9+8*(e^2)^2)*t^2=9)(weight:12*W=3+2*e^6+3*e^12)
   (phys:4*P=W*four (fun i=>four (fun j=>symbol (tetra k i) (projected k u (e^2) t i j)))):
   3*(9+8*e^4)*P=2*k^3*(3+2*e^6+3*e^12)*(9-e^4):=by
   rw [raw_sum] at phys
   have fact:=tilt_factor (e^2) u t proj norm
   have p:=congrArg (fun x:R=>x*(9+8*(e^2)^2)) phys
   have q:=congrArg (fun x:R=>x*(8*W*k^3)) fact
   have z:=congrArg (fun x:R=>x*(2*k^3)*(9-e^4)) weight
   grind

/-- The profile at the removable endpoint is ±2/(3√3). Its sign is
changed by reversing the four parent rays while the pair bracket is
unchanged on every smearing. -/
theorem nonzero_limit (k P:R)(kp:0<k)(n:3*k^2=1)
   (endpoint:3*(9+8*(0:R)^4)*P=2*k^3*(3+2*(0:R)^6+3*(0:R)^12)*(9-(0:R)^4)):
   P=2*k^3 ∧ 0<P ∧ 27*P^2=4:=by
   have v:=tetra_chiral k kp n;grind
#print axioms raw_sum
#print axioms exact_profile
#print axioms nonzero_limit
end LQG.Canonical.VarReadout.Third
