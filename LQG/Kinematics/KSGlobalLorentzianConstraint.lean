import LQG.Kinematics.KSDipoleWilsonContrast

/-! Exact homogeneous cubical nested-volume bracket and Lorentzian
constraint defect. The Euclidean and Lorentzian words are real
matrix contractions of the actual graph, not scalar trace squares. -/
namespace LQG.Kinematics.KS.GlobalLorentzianConstraint
open Lean.Grind
open LQG.Kinematics.KS.DipoleWilsonContrast
variable {R : Type} [CommRing R]

/-- Derivative of the actual homogeneous Euclidean volume pulse,
collected by independent densitized triad coefficients. -/
theorem kbar_group (a b c x y z X Y Z : R) :
    c*(a*X*y+b*x*Y)+a*(b*Y*z+c*y*Z)+b*(c*Z*x+a*z*X)=
      b*c*x*(Y+Z)+a*c*y*(X+Z)+a*b*z*(X+Y) := by
  grind only

/-- Three true pure su(2) matrices, with the tau normalization
factors to be restored in the physical coefficient. -/
theorem pure_triangle_trace (a b c : Vec R) :
    2*(prod (prod ⟨0,a⟩ ⟨0,b⟩) ⟨0,c⟩).s= -2*det a b c := by
  cases a
  cases b
  cases c
  simp only [prod,dot,cross,det]
  grind only

/-- Leading homogeneous real-Barbero vacuum constraint defect,
with denominator twelve cleared. x,y,z are squared connection
components and p,q,r are the three oriented weighted products. -/
theorem vacuum_defect (x y z p q r g : R) (h:p+q+r=0) :
    p*(2*(x+y)+3*(1+g^2)*(x+y+2*z))+
      q*(2*(y+z)+3*(1+g^2)*(y+z+2*x))+
      r*(2*(z+x)+3*(1+g^2)*(z+x+2*y)) =
    (1+3*g^2)*(p*z+q*x+r*y) := by
  grind only

/-- Rectangle weights 4/3 and -1/6 clear the linear normalization
and cubic defect of the actual sine symbol. -/
theorem rectangle_weights :
    (8: Int)*1-1*2=6 ∧ (8:Int)*1^3-1*2^3=0 := by decide +kernel

end LQG.Kinematics.KS.GlobalLorentzianConstraint
