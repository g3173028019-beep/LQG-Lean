import LQG.Canonical.ADMCurvedTangentConnection
/-! Infinitesimal spatial coordinate covariance for the actual
coordinate Ricci formula. The second derivatives of the shift in the
connection's transformation are necessary; the third derivatives
cancel only after antisymmetrization. This is the genuinely curved
ingredient in the distinct mixed D[X]-H[N] constraint calculation. -/
namespace LQG.Canonical.CurvedADM
open Lean.Grind Std
variable {R:Type} [CommRing R]
def commuteSpace (D:Derivs R):Prop:=∀i j f,D.d i (D.d j f)=D.d j (D.d i f)
def transportX (D:Derivs R)(x:Vec R)(f:R):R:=three (fun k=>x k*D.d k f)
def advDer (D:Derivs R)(x:Vec R):AlgDer R where
  d:=transportX D x
  add a b:=by simp only [transportX,D.add,Semiring.left_distrib,three_add]
  sub a b:=by simp only [transportX,D.sub,three];grind
  mul a b:=by simp only [transportX,D.mul,three];grind
theorem adv_three (D:Derivs R)(x:Vec R)(f:Ix→R):
    transportX D x (three f)=three (fun i=>transportX D x (f i)):=d_three (advDer D x) f
theorem adv_add (D:Derivs R)(x:Vec R)(a b:R):
    transportX D x (a+b)=transportX D x a+transportX D x b:=(advDer D x).add a b
theorem adv_sub (D:Derivs R)(x:Vec R)(a b:R):
    transportX D x (a-b)=transportX D x a-transportX D x b:=(advDer D x).sub a b
theorem adv_mul (D:Derivs R)(x:Vec R)(a b:R):
    transportX D x (a*b)=transportX D x a*b+a*transportX D x b:=(advDer D x).mul a b

theorem derivative_adv (D:Derivs R)(dc:commuteSpace D)(x:Vec R)(f:R)(i:Ix):
    D.d i (transportX D x f)=transportX D x (D.d i f)+three (fun a=>D.d i (x a)*D.d a f):=by
  unfold commuteSpace at dc
  simp only [transportX,three_d,D.mul];simp only [three,dc];grind

def lieLower (D:Derivs R)(x:Vec R)(q:Mat R)(i j:Ix):R:=
  transportX D x (q i j)+three (fun a=>D.d i (x a)*q a j+D.d j (x a)*q i a)
def lieConnection (D:Derivs R)(x:Vec R)(g:Gamma R)(k i j:Ix):R:=
  transportX D x (g k i j)+D.d i (D.d j (x k))+
    three (fun a=>D.d i (x a)*g k a j+D.d j (x a)*g k i a-g a i j*D.d a (x k))

theorem lie_conn_symmetric (D:Derivs R)(dc:commuteSpace D)(x:Vec R)(g:Gamma R)
    (gs:∀k i j,g k i j=g k j i)(k i j:Ix):
    lieConnection D x g k i j=lieConnection D x g k j i:=by
  unfold commuteSpace at dc;simp only [lieConnection,three,gs,dc];grind

set_option maxHeartbeats 2800000 in
/-- No metric or Einstein equation is used here: an arbitrary torsionfree
affine connection has this tensorial variation of its Ricci components. -/
theorem ricci_lie_transformation (D:Derivs R)(dc:commuteSpace D)(x:Vec R)(g:Gamma R)
    (gs:∀k i j,g k i j=g k j i)(i j:Ix):
    linearRicci D g (lieConnection D x g) i j=lieLower D x (coordRicci D g) i j:=by
  simp only [linearRicci,lieConnection,lieLower,coordRicci,three_d,D.add,D.sub,D.mul,
    derivative_adv D dc,adv_three,adv_add,adv_sub,adv_mul]
  unfold commuteSpace at dc
  simp only [three,gs,dc];grind

#print axioms ricci_lie_transformation
end LQG.Canonical.CurvedADM
