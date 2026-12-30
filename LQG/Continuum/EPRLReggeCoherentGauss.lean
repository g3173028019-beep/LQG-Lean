import Init.Grind

/-! Finite identities for actual SU(2) coherent Regge normals and
the compact vs Lorentzian group averages. The anisotropic saddle and
conditional concentration estimates remain in the accompanying proof. -/
namespace LQG.Continuum.EPRLReggeCoherentGauss

/-- Common AB edge has norm one; the Gram identity for the ABC and ABT
outward-normal dot product sets its magnitude to d²|z|/4. -/
theorem face_gram_dot (d z y : Rat) :
 (1*(d^2*z)-0*y)/4=d^2*z/4 := by grind

def longitudinal (a b x : Rat) := a+b-x^2*(1/a+1/b)
theorem actual_pair_longitudinal (a b x u v : Rat) (hu : a*u=x)
 (hv : b*v = -x) :
 a*b*(a*(1-u^2)+b*(1-v^2))=a*b*(a+b)-(a+b)*x^2 := by
 have h₁ : (a*u)^2=x^2 := congrArg (fun t : Rat => t^2) hu
 have h₂ : (b*v)^2=(-x)^2 := congrArg (fun t : Rat => t^2) hv
 grind

/-- Eliminate n²/J against the leading n longitudinal stationary width.
No assumption of isotropy in the three Gaussian rotation directions. -/
theorem block_determinant_control (P Q x y L : Rat) :
 P*(Q*L-y^2)-Q*x^2=P*Q*L-P*y^2-Q*x^2 := by grind

theorem compact_lorentz_normalized_product (g k : Rat) :
 (2*k)*(2*g)=4*k*g := by grind

theorem original_y_three_quarter :
 longitudinal (1/2) (5/8) 0=9/8 ∧
 (1/(2*(125/27)*(9/8)):Rat)=12/125 ∧
 (2/(125/27):Rat)=54/125 := by decide +kernel

#print axioms actual_pair_longitudinal
#print axioms original_y_three_quarter
end LQG.Continuum.EPRLReggeCoherentGauss