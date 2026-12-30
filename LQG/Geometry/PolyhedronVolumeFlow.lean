import LQG.Geometry.HaarTangentGeometry
namespace LQG.Geometry.PolyhedronVolumeFlow
open Lean.Grind LQG.Geometry.HaarTangentGeometry LQG.Geometry.CoherentGaussSupport
variable {R:Type} [CommRing R]
def tri (a b c:V R):R:=dot a (cross b c)
def edge (a b p q:V R):R:=dot (plus p q) (cross a b)
theorem centroid (a b c p q r:V R):dot (plus a (plus b c)) (plus (cross p (minus b c)) (plus (cross q (minus c a)) (cross r (minus a b))))-2*(tri p b c+tri a q c+tri a b r)= -(edge a b p q+edge b c q r+edge c a r p):=by
 simp only [tri,edge,plus,minus,dot,cross];grind
theorem magnetic (e n:V R) (w:CSpin R) (b:Bool):cadd (pauli e (pauli n w) b) (pauli n (pauli e w) b)=cscale (2*dot e n) (w b) ∧ csub (pauli e (pauli n w) b) (pauli n (pauli e w) b)=cmul (0,2) (pauli (cross e n) w b):=by
 cases b <;> constructor <;> apply Prod.ext <;> simp [pauli,cadd,csub,cmul,cscale,dot,cross] <;> grind
theorem response : let b:Int:=12;let p:Int:=9;let q:Int:=5;let v:=b*(p+q);let k:=b*(3*p+q);let dv:=45*(p+q)+b*(-60-108);let dk:=45*(3*p+q)+b*(3*(-60)-108);60*dv= -11*45*v ∧ 60*dk= -7*45*k:=by decide
#print axioms centroid
#print axioms magnetic
#print axioms response
end LQG.Geometry.PolyhedronVolumeFlow
