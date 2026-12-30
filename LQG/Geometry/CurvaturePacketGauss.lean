import LQG.Geometry.HaarTangentGeometry
namespace LQG.Geometry.CurvaturePacketGauss
open Lean.Grind LQG.Geometry.HaarTangentGeometry
variable {R:Type} [CommRing R]
def rot (a:R)(b z:V R):V R:=plus (times (a^2-norm b) z) (plus (times (2*dot b z) b) (times (-2*a) (cross b z)))
theorem one (a:R)(b z p:V R):dot p (rot a b z)-dot z (rot a b p)=(-4*a)*dot b (cross z p):=by simp only [rot,plus,times,norm,dot,cross];grind
def moment : List (V R×V R)→V R | []=>⟨0,0,0⟩ | (z,p)::t=>plus (cross z p) (moment t)
def phase (a:R)(b:V R):List (V R×V R)→R | []=>0 | (z,p)::t=>(dot p (rot a b z)-dot z (rot a b p))+phase a b t
theorem all_phase (a:R)(b:V R)(l:List (V R×V R)):phase a b l=(-4*a)*dot b (moment l):=by
 induction l with
 | nil=>simp only [phase,moment,dot];grind
 | cons e l ih=>rcases e with ⟨z,p⟩;simp only [phase,moment];rw [one,ih];simp only [plus,dot];grind
theorem distance (a:R)(b z:V R):norm (minus (rot a b z) z)=(a^2+norm b-1)^2*norm z+4*(norm b*norm z-(dot b z)^2):=by simp only [rot,plus,minus,times,norm,dot,cross];grind
#print axioms all_phase
#print axioms distance
end LQG.Geometry.CurvaturePacketGauss
