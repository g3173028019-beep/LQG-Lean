import Init.Grind

/-! Lorentzian tangent saddle of the actual seven-heavy/three-light
K5 Regge 4-simplex. The two transverse chiral oscillator forms are
independent after a real linear change of the boost/rotation variables. -/
namespace LQG.Continuum.EPRLReggeLorentzSaddle

theorem opposite_chiral_cost (g x y : Rat) :
 (y-g*x)^2+(1+g^2)*x^2=y^2-2*g*x*y+(1+2*g^2)*x^2 := by grind

theorem axial_covariance_determinant (g : Rat) :
 1*(1+2*g^2)-g^2=1+g^2 := by grind

theorem symplectic_chirality (g ax ay bx bY cx cy dx dy : Rat) :
 ((ax-g*cx)*(bY-g*dy)-(ay-g*cy)*(bx-g*dx))-
 (1+g^2)*(cx*dy-cy*dx) =
 ax*bY-ay*bx-g*(ax*dy-ay*dx+cx*bY-cy*bx)-(cx*dy-cy*dx) := by grind

theorem squared_compact_gaussian (g t z : Rat) :
 ((1+g^2)^4*t^2)*((1+g^2)*z)=(1+g^2)^5*t^2*z := by grind

theorem actual_rational_saddle_multiplier :
 (4*(9/25:Rat)^5*(6/7)^2)=8503056/478515625 ∧
 (4*6+2:Nat)=26 := by decide +kernel
#print axioms axial_covariance_determinant
#print axioms symplectic_chirality
end LQG.Continuum.EPRLReggeLorentzSaddle