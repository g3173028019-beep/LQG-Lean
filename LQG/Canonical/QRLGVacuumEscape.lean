import LQG.Canonical.QRLGTransverseCurvature
namespace LQG.Canonical.QRLGVacuum
open Lean.Grind Std LQG.Canonical.QRLGTT LQG.Canonical.QRLGTT.Ax
variable {R:Type}[Field R]
def ep:Ax→Ax→Ax→R
 | .x,.y,.z=>1| .y,.z,.x=>1| .z,.x,.y=>1| .x,.z,.y=> -1| .z,.y,.x=> -1| .y,.x,.z=> -1| _,_,_=>0
def gamma(v:R):Ax→Ax→R | .y,.z=> -v| .z,.y=> -v| _,_=>0
def de(v:R):Ax→Ax→Ax→R | .y,.x,.y=> -v| .y,.y,.x=>v| .z,.x,.z=>v| .z,.z,.x=> -v| _,_,_=>0
theorem torsion(v:R)(i a b:Ax):de v i a b+S (fun j=>ep i j b*gamma v j a-ep i j a*gamma v j b)=0:=by cases i <;>cases a <;>cases b <;>simp [de,S,gamma,ep] <;>grind
def K(a b s:R):Ax→Ax→R | .x,.x=>a| .y,.y=>b| .z,.z=>b| .y,.z=>s| .z,.y=>s| _,_=>0
theorem diagonal(a b s v beta:R)(h:beta*s=v)(i j:Ax)(ne:i≠j):gamma v i j+beta*K a b s i j=0:=by cases i <;>cases j <;>simp_all [K,gamma] <;>grind
def LC(v:R):Ax→Ax→Ax→R | .y,.x,.y=> -v| .y,.y,.x=>v| .z,.x,.z=>v| .z,.z,.x=> -v| _,_,_=>0
/-- Connection part of div K in an orthonormal frame, summed over all three directions. -/
theorem momentum(v a b s:R)(i:Ax):S (fun j=>S (fun l=>LC v j j l*K a b s l i+LC v j i l*K a b s j l))=0:=by cases i <;>simp [S,LC,K] <;>grind
theorem hamiltonian(v a b s:R)(solve:2*a*b+b^2=v^2+s^2): -2*v^2+(S fun i=>K a b s i i)^2-(S fun i=>S fun j=>(K a b s i j)^2)=0:=by simp [S,K];grind
variable [LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
theorem escape(v beta s avg:R)(hn:0<avg)(hv:v≠0)(h:beta*s=v): -2*avg*s≠0:=by
 have hs:s≠0:=by intro h0;subst s;apply hv;grind
 by_cases hp:0<s
 · have k:=OrderedRing.mul_pos hn hp;grind
 · have k:=OrderedRing.mul_pos hn (show 0< -s by grind);grind
#print axioms torsion
#print axioms momentum
#print axioms hamiltonian
#print axioms escape
end LQG.Canonical.QRLGVacuum
