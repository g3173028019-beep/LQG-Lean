import Std

/-! The exact symplectic ellipse test behind the nonlinear heteroclinic
result for two proper-time dust-graph saddles. This is not a Lean
formalization of the center-manifold or Smale theorems. -/
namespace LQG.Canonical.CubicDustShearHorseshoe

def trGram (a b c d : Rat) : Rat := a^2+b^2+c^2+d^2
def anis (a b c d : Rat) : Rat := a^2+c^2-b^2-d^2
def crossTerm (a b c d : Rat) : Rat := 2*(a*b+c*d)

theorem ellipseMismatch (a b c d x y : Rat) (hc : x^2+y^2=1) :
    2*((a*x+b*y)^2+(c*x+d*y)^2-1)=
    trGram a b c d-2+anis a b c d*(x^2-y^2)+
      2*crossTerm a b c d*x*y := by
  calc
    _=trGram a b c d*(x^2+y^2)-2+anis a b c d*(x^2-y^2)+
      2*crossTerm a b c d*x*y := by
        unfold trGram anis crossTerm
        grind
    _=_ := by rw [hc]; grind

/-- Equal oriented areas imply that nonrotation gives four transverse
crossing directions, not just nesting of the outgoing energy ellipse. -/
theorem ellipseDiscriminant (a b c d : Rat) (h : a*d-b*c=1) :
    (anis a b c d)^2+(crossTerm a b c d)^2-(trGram a b c d-2)^2=
    4*(trGram a b c d-2) := by
  calc
    _=4*(trGram a b c d-1-(a*d-b*c)^2) := by
      unfold trGram anis crossTerm
      grind
    _=_ := by rw [h]; grind

theorem squeezeWitness (a b c d : Rat) (h : a*d-b*c=1) :
    trGram a b c d-2=(a-d)^2+(b+c)^2 := by
  calc
    _=trGram a b c d-2*(a*d-b*c) := by rw [h]; grind
    _=_ := by unfold trGram; grind

theorem tangentAndRadial (p q x y : Rat) :
    (-p*y+q*x)^2+(p*x+q*y)^2=(p^2+q^2)*(x^2+y^2) := by grind

#print axioms ellipseDiscriminant
#print axioms squeezeWitness
end LQG.Canonical.CubicDustShearHorseshoe
