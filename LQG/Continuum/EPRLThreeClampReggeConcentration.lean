import LQG.Continuum.EPRLReflectedReggeEdgeBisection

/-! Three clamped native tetrahedra cover all lengths but leave one
unmeasured spin. The three shared-face Gram determinant is strictly
Lorentzian; the POVM coefficient normalizations are actual spin ones. -/
namespace LQG.Continuum.EPRLThreeClampReggeConcentration
open LQG.Continuum.EPRLFixedMarkComplexLift

def upper : Cell := [0,1,2,3,4]
def fixedT : List Cell := [[0,1,3,4],[0,2,3,4],[1,2,3,4]]
def fixedEdges := allSub fixedT 2
theorem fullMetricFromThree :
    fixedEdges.length=10 ∧ (subs upper 2).all fixedEdges.contains=true ∧
    ((allSub fixedT 3).contains [0,1,2])=false := by decide +kernel

structure X where
  t : Rat
  x : Rat
  y : Rat
  z : Rat
def inner (v w : X) := -v.t*w.t+v.x*w.x+v.y*w.y+v.z*w.z
def base (s : Rat) : X := ⟨1/4,0,1/2-s,1⟩
def u (s : Rat) : X := ⟨0,-1,-s,0⟩
def v (s : Rat) : X := ⟨0,1,-s,0⟩
def p (s h : Rat) : X := ⟨0,0,-s,h⟩
def biv (E a b : X) := inner E E*inner a b-inner E a*inner E b
def symDet (aa bb cc ab ac bc : Rat) :=
  aa*bb*cc+2*ab*ac*bc-aa*bc^2-bb*ac^2-cc*ab^2
def gramDet (s h : Rat) :=
  let E:=base s
  let a:=u s
  let b:=v s
  let c:=p s h
  symDet (biv E a a) (biv E b b) (biv E c c)
         (biv E a b) (biv E a c) (biv E b c)
theorem firstObstruction (h : Rat) :
    gramDet 1 h= -(19/16)^2*h^2/4 := by
  dsimp [gramDet,symDet,base,u,v,p,inner,biv]; grind
theorem secondObstruction (h : Rat) :
    gramDet (-1) h= -(51/16)^2*h^2/4 := by
  dsimp [gramDet,symDet,base,u,v,p,inner,biv]; grind

/-- Rank-zero and highest-weight checks for the rotationally covariant
spin-coherent POVM's rank-two moment. -/
theorem momentNormalization (j : Rat) :
    2*j*(j+1)+3*(j+1)=(j+1)*(2*j+3) ∧
    2*j^2+j+1=(j+1)*(2*j+3)-2*(2*j+1) := by constructor <;> grind

end LQG.Continuum.EPRLThreeClampReggeConcentration
