import LQG.Kinematics.AnalyticMeshHaarGateSelection
import LQG.Kinematics.AnalyticMeshShrinkingWilsonCurvature
/-! Physical half-traces on the independent *face* coordinates. The
weight list may be nonuniform. On any one mesh the expectation of its
normalized Wilson defect equals one and the variance is sum w²/4.
No independence between successive refinements is used. -/
namespace LQG.Kinematics.AnalyticMesh.FaceElimination.FaceAverage
open Lean.Grind
open LQG.Kinematics.PetalOrientation (Spin)
open LQG.Kinematics.PetalOrientation.WilsonReference.Fund
open LQG.Kinematics.PetalOrientation.Tetra
variable {R:Type}[Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
def value (w:R)(p:Spin R):R:=(w*(2:R)⁻¹)*tr p
def W:(ws:List R)→HaarCircuit.Tuple (Spin R) ws.length→R
 | [],_=>0 | w::ws,p=>value w p.1+W ws p.2
def moment (M:Haar R):(n:Nat)→(HaarCircuit.Tuple (Spin R) n→R)→R
 | 0,F=>F () | n+1,F=>M.I (fun x=>moment M n (fun tail=>F (x,tail)))
def sq:List R→R | []=>0 | w::ws=>w*w+sq ws
theorem one (M:Haar R)(a t:R):M.I (fun x=>a+t*tr x)=a:=by
 rw [M.addTest (.base (.constant _)) (.scalar _ .fundamental),M.norm,M.scaleTest _ Test.fundamental,mean];grind
theorem two (M:Haar R)(a t c:R):M.I (fun x=>(a+t*tr x)*(a+t*tr x)+c)=a*a+t*t+c:=by
 have P:Test (fun x:Spin R=>tr x*tr x):=.base LQG.Kinematics.PetalOrientation.MixedOrbit.poly_trace
 have E:(fun x:Spin R=>(a+t*tr x)*(a+t*tr x)+c)=(fun x=>((a*a+c)+(2*a*t)*tr x)+(t*t)*(tr x*tr x)):=by funext x;grind
 rw [E,M.addTest (.sum (.base (.constant _)) (.scalar _ .fundamental)) (.scalar _ P),M.scaleTest _ P,norm,one];grind
theorem first (M:Haar R)(ws:List R)(a:R):moment M ws.length (fun x=>a+W ws x)=a:=by
 induction ws generalizing a with
 | nil=>change a+0=a;grind
 | cons w ws ih=>
   change M.I (fun p=>moment M ws.length (fun y=>a+(value w p+W ws y)))=a
   have inner (p:Spin R):moment M ws.length (fun y=>a+(value w p+W ws y))=a+value w p:=by
     rw [show (fun y=>a+(value w p+W ws y))=(fun y=>(a+value w p)+W ws y) from funext (fun _=>by grind)]
     exact ih _
   rw [funext inner];exact one ..
theorem second (M:Haar R)(ws:List R)(a:R):
 moment M ws.length (fun x=>(a+W ws x)*(a+W ws x))=a*a+(4:R)⁻¹*sq ws:=by
 induction ws generalizing a with
 | nil=>change (a+0)*(a+0)=a*a+(4:R)⁻¹*0;grind
 | cons w ws ih=>
   change M.I (fun p=>moment M ws.length (fun y=>(a+(value w p+W ws y))*(a+(value w p+W ws y))))=_
   have inner (p:Spin R):moment M ws.length (fun y=>(a+(value w p+W ws y))*(a+(value w p+W ws y)))=
      (a+value w p)*(a+value w p)+(4:R)⁻¹*sq ws:=by
     rw [show (fun y=>(a+(value w p+W ws y))*(a+(value w p+W ws y)))=(fun y=>((a+value w p)+W ws y)*((a+value w p)+W ws y)) from funext (fun _=>by grind)]
     exact ih _
   rw [funext inner];change M.I (fun p=>(a+w*2⁻¹*tr p)*(a+w*2⁻¹*tr p)+4⁻¹*sq ws)=_
   rw [two,sq]
   have h:=Field.mul_inv_cancel (a:=(2:R)) (by grind);have g:=Field.mul_inv_cancel (a:=(4:R)) (by grind);grind
def mass:List R→R | []=>0 | w::ws=>w+mass ws
theorem mesh_max (ws:List R)(cap:R)(bounded:∀w∈ws,0≤w ∧ w≤cap):sq ws≤cap*mass ws:=by
 induction ws with
 | nil=>simp [sq,mass];grind
 | cons w ws ih=>
   obtain ⟨lo,hi⟩:=bounded w List.mem_cons_self
   have t:=ih (fun z h=>bounded z (List.mem_cons_of_mem _ h))
   have z:=OrderedRing.mul_nonneg lo (show 0≤cap-w by grind)
   change w*w+sq ws≤cap*(w+mass ws);grind
#print axioms first
#print axioms second
#print axioms mesh_max
end LQG.Kinematics.AnalyticMesh.FaceElimination.FaceAverage
