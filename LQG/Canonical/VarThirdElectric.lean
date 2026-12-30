import LQG.Canonical.VarThirdMeasured
/-! Independent electric operator on the true first-child rays:
for the specified affine f its finite displacement is already exact.
No third-order equality is defined by equating the two operators. -/
namespace LQG.Canonical.VarReadout.Third
open Lean.Grind Std Cofactor Reg
variable {R:Type}[Field R][LT R][LE R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
def electricChild (e h cas:R)(a:V R)(b:Ray→V R):R:=
  shift16 h cas (fun j=>(e*a.x)*(b j).y+(e*a.y)*(b j).x)
    (fun _=>1+e*a.z) (fun j=>1+e*a.z+h*(b j).z)
theorem evalChild (e h cas:R)(hp:0<h)(spin:4*cas=3)(a:V R)(b:Ray→V R):
   electricChild e h cas a b=4*e*four (fun j=>symbol a (b j)):=by
  unfold electricChild
  rw [electric_value h cas hp spin _ _ _ (fun j=>(b j).z) (by intro j;grind)]
  simp only [four,quadratic_jet];grind
/-- Q/16 is i times the electric operator composed with a genuine
outer H, in c_H³ λ³ units; P is the two-H commutator on that same H.
Any positive h separating the child deformation gives its exact slope. -/
theorem third_ward (e h cas W P Q:R)(ep:0<e)(hp:0<h)(spin:4*cas=3)(a:Ray→V R)(b:Ray→Ray→V R)
    (HH:4*P=W*four (fun i=>four (fun j=>symbol (a i) (b i j))))
    (O:e*Q=four (fun i=>W*electricChild e h cas (a i) (b i))):
   Q=16*P:=by
  simp only [evalChild e h cas hp spin] at O
  have t:=congrArg (fun z:R=>4*e*z) HH
  unfold four at O t
  have one:=Field.mul_inv_cancel (Preorder.ne_of_gt ep)
  have eq:e*(Q-16*P)=0:=by grind
  have r:=congrArg (fun z:R=>z*e⁻¹) eq
  have q:=congrArg (fun z:R=>z*(Q-16*P)) one;grind
/-- Path-ordering distinction: no third-stage calculation is needed
to prove that a propagation child whose only active vertex remains at
the origin gives exactly zero for the inner bracket on the chosen jet. -/
theorem unchanged (b:Ray→V R)(v:R→R)(linearAtZero:v 0=0):
    v (four (fun j=>symbol zeroV (b j)))=0:=by
  have h:four (fun j=>symbol zeroV (b j))=0:=by simp only [four,original_zero];grind
  rw [h,linearAtZero]
#print axioms evalChild
#print axioms third_ward
end LQG.Canonical.VarReadout.Third
