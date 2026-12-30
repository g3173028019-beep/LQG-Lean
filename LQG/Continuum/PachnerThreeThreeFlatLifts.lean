import LQG.Continuum.PachnerThreeThreeNormal
/-! Exact tangent classification at the 3→3 circuit. The 24 coordinate
velocity components map to 15 signed boundary length-square velocities.
An independently derived 14-column right inverse realizes all tangent
coordinates satisfying the single flatness relation. The rows are
integer certificates for the fixed geometry, not a surrogate Jacobian. -/
namespace LQG.Continuum.ReggeCube.ThreeThree
open LQG.Continuum.ReggeCube
def component (v:Vec):Nat→Int
 | 0=>v.t
 | 1=>v.x
 | 2=>v.y
 | _=>v.z
def jac (e:Fin 15)(v r:Nat):Int:=
 let ij:=ep e
 2*(if r=0 then -1 else 1)*component (evec ij.1 ij.2) r*
  ((if ij.1=v then 1 else 0)-(if ij.2=v then 1 else 0))
def columns:Array (Nat×Nat):=#[(0,0),(0,1),(0,2),(0,3),(1,0),(1,1),(1,2),(1,3),(2,0),(2,1),(2,3),(3,0),(3,3),(4,3)]
def coeff:Array (Array Int):=#[
 #[0,216,0,0,0,0,0,0,0,0,0,0,0,0],
 #[-48,-120,-240,0,0,0,0,0,0,0,0,0,0,0],
 #[-48,-120,-24,-216,0,0,0,0,0,0,0,0,0,0],
 #[-48,-120,-24,216,0,0,0,0,0,0,0,0,0,0],
 #[0,0,0,0,-144,72,-288,0,0,0,0,0,0,0],
 #[0,0,0,0,96,24,48,0,0,0,0,0,0,0],
 #[0,0,0,0,96,24,264,-216,0,0,0,0,0,0],
 #[0,0,0,0,96,24,264,216,0,0,0,0,0,0],
 #[0,-180,0,0,24,-12,48,0,72,0,0,0,0,0],
 #[0,-18,0,0,132,-66,264,0,-36,-108,-216,0,0,0],
 #[0,-18,0,0,132,-66,264,0,-36,-108,216,0,0,0],
 #[4,100,20,0,-52,-4,-44,0,-36,0,0,-36,-216,0],
 #[4,100,20,0,-52,-4,-44,0,-36,0,0,-36,216,0],
 #[22,19,2,108,-88,23,-242,108,36,54,108,18,108,216]]
def basisLift (b:Fin 14)(e:Fin 15):Int:=
 ((List.finRange 14).map (fun k=>
   let vc:=columns[k.val]!
   jac e vc.1 vc.2 * (coeff[b.val]!)[k.val]!)).sum
def desired (b:Fin 14)(e:Fin 15):Int:=if e.val=0 then -sigma b.succ else if e=b.succ then 1 else 0
theorem all_tangents (b:Fin 14)(e:Fin 15):basisLift b e=864*desired b e:=by
 revert b e;decide +kernel
theorem orthogonal (v:Fin 6)(r:Fin 4):
 ((List.finRange 15).map (fun e=>sigma e*jac e v.val r.val)).sum=0:=by
 revert v r;decide +kernel

#print axioms all_tangents
#print axioms orthogonal
end LQG.Continuum.ReggeCube.ThreeThree
