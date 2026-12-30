import LQG.Kinematics.AnalyticMeshWilsonFourthHaar
/-! A full quartic, not just a single fourth power. The two opposite
center lifts of each of twelve rotations integrate every polynomial of
the fundamental trace through degree four exactly, pointwise relative
to an arbitrary starting physical holonomy. -/
namespace LQG.Kinematics.AnalyticMesh.FaceElimination.PlateHaar
open Lean.Grind
open LQG.Kinematics.PetalOrientation (Spin V Q)
open LQG.Kinematics.PetalOrientation.WilsonReference.Fund
variable {R:Type}[Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
def squared (x:R):R:=x*x
theorem second_design (q:Spin R):total (fun p=>squared (tr (p*q))) rotations=12:=by
 dsimp only [rotations,total]
 rw [ClosedCarrier.Laws.unitL]
 repeat rw [trace_half]
 have n:=congrArg (fun z:R=>12*z) q.property
 change squared (2*q.val.s)+(squared (2*(0*q.val.s-(1*q.val.v.x+0*q.val.v.y+0*q.val.v.z)))+
  (squared (2*(0*q.val.s-(0*q.val.v.x+1*q.val.v.y+0*q.val.v.z)))+
  (squared (2*(0*q.val.s-(0*q.val.v.x+0*q.val.v.y+1*q.val.v.z)))+_)))=_
 dsimp [squared,bump,sign,Q.norm,V.dot] at n ⊢;grind
def pol (a b c d e x:R):R:=a+b*x+c*squared x+d*squared x*x+e*fourth x
def pair (q p:Spin R)(k:R→R):R:=k (tr (p*q))+k (tr ((minusOne*p)*q))
theorem pair_pol (q p:Spin R)(a b c d e:R):
 pair q p (pol a b c d e)=2*a+(2*c)*squared (tr (p*q))+(2*e)*f4 (p*q):=by
 unfold pair;rw [ClosedCarrier.Laws.assoc,odd];dsimp [pol,squared,fourth,f4];grind
theorem linear_total (ks:List (Spin R))(f g:Spin R→R)(a b c:R):
 total (fun p=>a+b*f p+c*g p) ks=total (fun _=>a) ks+b*total f ks+c*total g ks:=by
 induction ks with
 | nil=>dsimp [total];grind
 | cons k ks ih=>change (a+b*f k+c*g k)+total _ ks=(a+total _ ks)+b*(f k+total _ ks)+c*(g k+total _ ks);rw [ih];grind
theorem universal (q:Spin R)(a b c d e:R):
 total (fun p=>pair q p (pol a b c d e)) rotations=24*(a+c+2*e):=by
 rw [show (fun p=>pair q p (pol a b c d e))=(fun p=>2*a+2*c*squared (tr (p*q))+2*e*f4 (p*q)) from funext (fun _=>pair_pol ..),
   linear_total,second_design,cubature]
 dsimp only [rotations,total];grind
theorem fourth_shift (q:Spin R)(x t:R):
 total (fun p=>pair q p (fun u=>fourth (x+t*u))) rotations=24*(fourth x+6*squared x*squared t+2*fourth t):=by
 have e:(fun u=>fourth (x+t*u))=pol (fourth x) (4*x*x*x*t) (6*squared x*squared t) (4*x*t*t*t) (fourth t):=by funext u;dsimp [pol,fourth,squared];grind
 rw [e,universal]
#print axioms universal
#print axioms fourth_shift
end LQG.Kinematics.AnalyticMesh.FaceElimination.PlateHaar
