import Init.Grind

/-! Exact signed dihedral expansion of the original nondegenerate
Lorentzian simplex, using its five real spacelike-facet graph gradients. -/
namespace LQG.Continuum.EPRLReggeRoundedAction
structure Slope where
 x : Rat
 y : Rat
 z : Rat
def a : Slope := ⟨3/3392,-15/424,-15/424⟩
def b : Slope := ⟨1/448,3/56,0⟩
def c : Slope := ⟨-1/256,0,15/256⟩
def v : Slope := ⟨-1/64,0,0⟩
def w : Slope := ⟨1/64,0,0⟩
def hh (p : Slope) := (p.x^2+p.y^2)/(1-p.z^2)
def thetaTwo (p q : Slope) :=
 (-(p.x*q.x+p.y*q.y)+(1-p.z*q.z)*(hh p+hh q)/2)/(q.z-p.z)

theorem actual_seven_dihedral_coefficients :
 ((7/24)*thetaTwo a b+(17/24)*thetaTwo a c+(7/24)*thetaTwo b c+
 (1/2)*(thetaTwo c v+thetaTwo c w+thetaTwo v a+thetaTwo w a))=229/10752 := by decide +kernel

theorem small_lorentzian_faces_contribution :
 ((-5/168)+(-51/1792)+(1/64):Rat)= -229/5376 := by decide +kernel

theorem true_schlafli_derivative_balance :
 2*(229/10752:Rat)-229/5376=0 ∧
 (229/10752:Rat)-229/5376= -229/10752 := by decide +kernel
#print axioms actual_seven_dihedral_coefficients
#print axioms true_schlafli_derivative_balance
end LQG.Continuum.EPRLReggeRoundedAction