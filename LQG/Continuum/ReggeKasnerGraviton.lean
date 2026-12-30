import Init.Grind
/-! Original four-dimensional odd metric Hessian on curved Kasner:
algebraic certificates for the discrete reduction and conserved wave pair.
The original Lorentz angle identities and analytic estimates are in notes. -/
namespace LQG.Continuum.ReggeKasnerGraviton
theorem real_edge_ground_transform (s t p q : Rat) :
 (s*p-t*q)^2-(s-t)*(s*p^2-t*q^2)=s*t*(p-q)^2 := by grind
def bottom (h l u : Rat) := (4*h^2+l^2-u^2)/(8*h*l)
def top (h l u : Rat) := (4*h^2+u^2-l^2)/(8*h*u)
def timeEdge (h l u : Rat) := -(l+u)/(4*h)
theorem true_raw_strip :
  bottom (1/4) (11/10) (9/10)=13/44 ∧
  top (1/4) (11/10) (9/10)= -1/12 ∧
  timeEdge (1/4) (11/10) (9/10)= -2 := by decide +kernel
theorem conserved_leapfrog_pair (a b c u v u0 v0 u1 v1 : Rat)
  (hu : a*u0+b*u+c*u1=0) (hv : a*v0+b*v+c*v1=0) :
   c*(u*v1-v*u1) = a*(u0*v-v0*u) := by grind
theorem bessel_power_and_flux : (3/4:Rat)*(4/3)=1 ∧
  (4/3:Rat)*2=8/3 ∧ (1/4:Rat)*(1/2)*(8/3)=1/3 := by decide +kernel
#print axioms real_edge_ground_transform
#print axioms conserved_leapfrog_pair
end LQG.Continuum.ReggeKasnerGraviton
