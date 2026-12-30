import LQG.Kinematics.AnalyticMeshWilsonQuarticDesign
/-! Exact fourth cumulant of a weighted physical plate with independent
Haar face slots. node is the genuine quaternion degree-four cubature
above, not a declared Gaussian or an assumption of independent moments.
The sum of fourth powers of the cell weights is an exact non-Gaussian
correction to the Wick value. -/
namespace LQG.Kinematics.AnalyticMesh.FaceElimination.PlateHaar
open Lean.Grind
open LQG.Kinematics.PetalOrientation (Spin)
variable {R:Type}[Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
def node (f:R→R):R:=(24:R)⁻¹*total (fun p=>pair (1:Spin R) p f) rotations
theorem node_pol (a b c d e:R):node (pol a b c d e)=a+c+2*e:=by
 unfold node;rw [universal];have h:=Field.mul_inv_cancel (a:=(24:R)) (by grind);grind
def plate:List R→(R→R)→R | [],f=>f 0 | w::ws,f=>node (fun x=>plate ws (fun y=>f (w*x+y)))
def weight2:List R→R | []=>0 | w::ws=>squared w+weight2 ws
def weight4:List R→R | []=>0 | w::ws=>fourth w+weight4 ws
theorem full (ws:List R)(a:R):plate ws (fun y=>fourth (a+y))=
 fourth a+6*squared a*weight2 ws+3*squared (weight2 ws)-weight4 ws:=by
 induction ws generalizing a with
 | nil=>dsimp [plate,weight2,weight4,squared,fourth];grind
 | cons w ws ih=>
   let K:=weight2 ws;let D:=weight4 ws
   have join (u:R):plate ws (fun y=>fourth (a+(w*u+y)))=fourth (a+w*u)+6*squared (a+w*u)*K+3*squared K-D:=by
     have eq:(fun y=>fourth (a+(w*u+y)))=(fun y=>fourth ((a+w*u)+y)):=by funext y;exact congrArg fourth (by grind)
     rw [eq];exact ih _
   let A:=fourth a+6*squared a*K+3*squared K-D
   let B:=4*a*a*a*w+12*a*w*K
   let C:=6*squared a*squared w+6*squared w*K
   let D3:=4*a*w*w*w
   have polynomial:(fun u=>fourth (a+w*u)+6*squared (a+w*u)*K+3*squared K-D)=pol A B C D3 (fourth w):=by
     funext u;dsimp [pol,A,B,C,D3,fourth,squared];grind
   unfold plate;rw [funext join,polynomial,node_pol]
   change A+C+2*fourth w=fourth a+6*squared a*(squared w+K)+3*squared (squared w+K)-(fourth w+D)
   dsimp [A,C,fourth,squared];grind
theorem cumulant (ws:List R):plate ws fourth-3*squared (weight2 ws)= -weight4 ws:=by
 have s:=full ws (0:R)
 have e:(fun y:R=>fourth (0+y))=fourth:=by funext y;exact congrArg fourth (by grind)
 rw [e] at s;dsimp [fourth,squared] at s ⊢;grind
#print axioms full
#print axioms cumulant
end LQG.Kinematics.AnalyticMesh.FaceElimination.PlateHaar
