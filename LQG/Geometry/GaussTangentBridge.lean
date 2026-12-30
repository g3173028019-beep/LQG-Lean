import LQG.Geometry.MagneticHaarWordJet
/-! Exact common Haar translation in the independently weighted
bundle characteristic function, including all independent proportions. -/
namespace LQG.Geometry.GaussTangentBridge
open Lean.Grind LQG.Geometry.HaarTangentGeometry
open LQG.Geometry.MagneticHaarWordJet (O)
variable {R:Type} [CommRing R]
abbrev Entry (R:Type):=R×V R
def mass:List (Entry R)→R | []=>0 | (p,_)::t=>p+mass t
def mean:List (Entry R)→V R | []=>O | (p,x)::t=>plus (times p x) (mean t)
def shifted (y:V R):List (Entry R)→R | []=>0 | (p,x)::t=>p*norm (plus y x)+shifted y t
def moment:List (Entry R)→R | []=>0 | (p,x)::t=>p*norm x+moment t
theorem expand (y:V R) (l:List (Entry R)):
 shifted y l=mass l*norm y+2*dot y (mean l)+moment l:=by
 induction l with
 | nil=>simp only [shifted,mass,mean,moment,O,dot];grind
 | cons a l ih=>
   rcases a with ⟨p,x⟩;simp only [shifted,mass,mean,moment,ih,norm,dot,plus,times];grind
theorem center (y:V R) (l:List (Entry R)) (one:mass l=1):
 shifted y l=norm (plus y (mean l))+(moment l-norm (mean l)):=by
 rw [expand,one];simp only [norm,dot,plus];grind
theorem gram_three (a b c d:R) (one:a+b+c+d=1):
 let X:V R:=⟨a-a*a,-a*b,-a*c⟩
 let Y:V R:=⟨-a*b,b-b*b,-b*c⟩
 let Z:V R:=⟨-a*c,-b*c,c-c*c⟩
 skew X Y Z=a*b*c*d:=by simp only [skew,cross,dot];grind
theorem closure_det (s t u v:R) (x y z:V R) :
 let w:=times (-1) (plus x (plus y z))
 s*skew x y z+t*skew x y w+u*skew x z w+v*skew y z w=(s-t+u-v)*skew x y z:=by
 simp only [skew,cross,dot,times,plus];grind
#print axioms center
#print axioms closure_det
#print axioms gram_three
end LQG.Geometry.GaussTangentBridge
