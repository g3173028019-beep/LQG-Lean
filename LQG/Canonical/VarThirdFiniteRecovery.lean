import LQG.Canonical.VarOrientedRayRecovery
/-! In fact a common sufficiently small outer cutoff need not be
removed to reconstruct the four rays after taking the inner pair
(or evaluating its finite independent electric shift). The whole
angular factor is a common nonzero scalar, not a fit to the data. -/
namespace LQG.Canonical.VarReadout.Third
open Lean.Grind Std Cofactor Reg
variable {R:Type}[Field R][LT R][LE R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
def electricXi (e h cas:R)(xi a:V R)(b:Ray→V R):R:=
   shift16 h cas (fun j=>2*e*dot xi a*dot xi (b j))
     (fun _=>1+e*dot xi a) (fun j=>1+e*dot xi a+h*dot xi (b j))
theorem xi_value (e h cas:R)(hp:0<h)(spin:4*cas=3)(xi a:V R)(b:Ray→V R):
   electricXi e h cas xi a b=4*e*four (fun j=>quadSymbol xi a (b j)):=by
  unfold electricXi;rw [electric_value h cas hp spin _ _ _ (fun j=>dot xi (b j)) (by intro j;grind)]
  unfold four quadSymbol;grind
theorem rotatedProfile(A:Matrix R)(e k u t W P:R)(xi:V R)(proj:3*u=3+e^2)
    (norm:(9+8*(e^2)^2)*t^2=9)(weight:12*W=3+2*e^6+3*e^12)
    (phys:4*P=W*four (fun i=>four (fun j=>quadSymbol xi (rotated A k i) (forward A (projected k u (e^2) t i j))))):
    6*(9+8*e^4)*P=moment (rotated A k) xi*(3+2*e^6+3*e^12)*(9-e^4):=by
  have pairR(v:V R):dot xi (forward A v)=dot (transpose A xi) v:=by dsimp only [dot,forward,transpose];grind
  have eg(i j):quadSymbol xi (rotated A k i) (forward A (projected k u (e^2) t i j))=
    quadSymbol (transpose A xi) (tetra k i) (projected k u (e^2) t i j):=by simp only [quadSymbol,rotated,pairR]
  simp only [eg] at phys
  have z:=cubic_profile e k u t W P (transpose A xi) proj norm weight phys
  simpa only [moment,rotated,four,pairR] using z

theorem finite_recovery(A B:Matrix R)(a:orth A)(b:orth B)(k e u t W:R)(kp:0<k)(normk:3*k^2=1)
    (e0:0≤e)(cut:e≤1)(proj:3*u=3+e^2)
    (lens:(9+8*(e^2)^2)*t^2=9)(weight:12*W=3+2*e^6+3*e^12)
    (PA PB:Probe→R)
    (observed:∀i,PA i=PB i)
    (fixedA:∀i,4*PA i=W*four (fun j=>four (fun s=>quadSymbol (direction i) (rotated A k j) (forward A (projected k u (e^2) t j s)))))
    (fixedB:∀i,4*PB i=W*four (fun j=>four (fun s=>quadSymbol (direction i) (rotated B k j) (forward B (projected k u (e^2) t j s))))):
    ∀v:V R,(∃i,v=rotated A k i) ↔ (∃j,v=rotated B k j):=by
   apply recover_rays A B a b k kp normk
   have es:=OrderedRing.mul_nonneg (show 0≤1-e by grind) (show 0≤1+e by grind)
   have e4:=OrderedRing.mul_nonneg (show 0≤1-e^2 by grind) (show 0≤1+e^2 by have x:0≤e^2:=OrderedRing.sq_nonneg;grind)
   have p6:0≤(e^3)^2:=OrderedRing.sq_nonneg;have p12:0≤(e^6)^2:=OrderedRing.sq_nonneg
   let C:=(3+2*e^6+3*e^12)*(9-e^4)
   have cn:C≠0:=Preorder.ne_of_gt (OrderedRing.mul_pos (show 0<3+2*e^6+3*e^12 by grind) (show 0<9-e^4 by grind))
   intro i
   have h:=rotatedProfile A e k u t W (PA i) (direction i) proj lens weight (fixedA i)
   have j:=rotatedProfile B e k u t W (PB i) (direction i) proj lens weight (fixedB i)
   rw [observed i] at h
   have eq:moment (rotated A k) (direction i)*C=moment (rotated B k) (direction i)*C:=by dsimp [C];grind
   have t1:=congrArg (fun x:R=>x*C⁻¹) eq
   have i1:=congrArg (fun x:R=>x*moment (rotated A k) (direction i)) (Field.mul_inv_cancel cn)
   have i2:=congrArg (fun x:R=>x*moment (rotated B k) (direction i)) (Field.mul_inv_cancel cn);grind
#print axioms xi_value
#print axioms finite_recovery
end LQG.Canonical.VarReadout.Third
