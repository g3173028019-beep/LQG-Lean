import LQG.Geometry.HaarTangentGeometry
namespace LQG.Geometry.TreeBendingReadout
open Lean.Grind LQG.Geometry.HaarTangentGeometry
set_option maxHeartbeats 2800000
variable {R:Type} [CommRing R]
theorem orbit (e a b:V R):dot (cross e a) b=dot e (cross a b) ∧ dot e (cross (cross e a) b)=dot e a*dot e b-norm e*dot a b:=by
 simp only [dot,cross,norm];grind
theorem circle (e a b:V R):norm e*(dot e (cross a b))^2+(norm e*dot a b-dot e a*dot e b)^2=(norm e*norm a-(dot e a)^2)*(norm e*norm b-(dot e b)^2):=by
 simp only [dot,cross,norm];grind
def lo (j A U:R):R:=A*j^2+U*j-U^2
def hi (j A U:R):R:=A*(j+1)^2-U*(j+1)-U^2
def quad (C A U:R):R:=6*U^2-3*U-2*C*A
theorem second (j A B U V:R):let C:=j*(j+1);let T:=(2*j-1)*(2*j+1)*(2*j+3);6*T*U^2*V^2+6*(j+1)^2*(2*j+3)*lo j A U*lo j B V+6*j^2*(2*j-1)*hi j A U*hi j B V=2*A*B*C^2*T+3*U*V*C*T+C*(2*j+1)*quad C A U*quad C B V:=by
 simp only [lo,hi,quad];grind
#print axioms orbit
#print axioms circle
#print axioms second
end LQG.Geometry.TreeBendingReadout
