import Init.Grind
/-! Exact scalar certificates for the physical, uncut coherent Lorentz vertex:
Cartan beta compression, diameter-triangle conflict and integrable K5 stars. -/
namespace LQG.Continuum.ReggeEPRLUncutTail

/-- x is the squared affine projective radius; q=exp(R) the genuine
relative boost. The second term is exactly the beta-mode damping. -/
theorem shifted_magnetic_denominator (q x : Rat) :
 (1+q*x)*(q+x)=q*(1+x)^2+x*(q-1)^2 := by grind

/-- t=x/(1+x), so x/(1+x)^2 is the same as t(1-t). -/
theorem beta_window_factor (x t : Rat) (h : t*(1+x)=x) :
 t*(1-t)*(1+x)^2=x := by
 have h' : (1-t)*(1+x)=1 := by grind
 calc t*(1-t)*(1+x)^2 = (t*(1+x))*((1-t)*(1+x)) := by grind
      _ = x := by rw [h,h'];grind

/-- Two sides from at least one endpoint of a diameter are long. -/
theorem two_long_sides (diameter ac bc : Rat) (triangle : diameter≤ac+bc) :
 diameter≤2*ac ∨ diameter≤2*bc := by grind

/-- Exact cosine-defect numerator, with H the cosine law and Hdiff
hyperbolic subtraction. This selects the actual angle at vertex a. -/
theorem hyperbolic_angle_defect (cD cL sD sL cBC cDiff cosAngle : Rat)
 (H : cBC=cD*cL-sD*sL*cosAngle) (Hdiff : cDiff=cD*cL-sD*sL) :
 sD*sL*(1-cosAngle)=cBC-cDiff := by grind

/-- Real projective-sphere angle triangle forces one of two distinct
prescribed unsigned face axes to badly miss its Cartan axis. -/
theorem one_bad_endpoint (separation y u v : Rat)
 (positive : 0≤separation) (tri : separation≤u+y+v) (cluster : 4*y≤separation) :
 separation≤3*u ∨ separation≤3*v := by grind

def starHits (a b k : Fin 5) : Nat := if a=k ∨ b=k then 1 else 0
theorem every_link_in_two_stars : ∀ a b : Fin 5, a≠b →
 starHits a b 0 + starHits a b 1 + starHits a b 2 +
 starHits a b 3 +starHits a b 4=2 := by decide +kernel
/-- We reserve one tenth of a bad link's power for spin suppression;
remaining uniform star exponent 9/4 exceeds H³ volume exponent 2. -/
theorem hyperbolic_integrability_margin : (2:Rat)< (9/10)*(5/2) := by decide +kernel
#print axioms beta_window_factor
#print axioms one_bad_endpoint
#print axioms every_link_in_two_stars
end LQG.Continuum.ReggeEPRLUncutTail
