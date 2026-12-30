import Init.Grind
/-! Exact algebra behind the on-shell original oblique soft row and
observable-only homogeneous adjoint for the nonlinear vacuum response. -/
namespace LQG.Continuum.ReggeGowdyMeanAdjoint
theorem genuine_quartic_shape (s S : Rat) :
 2*S*s^3-(2*S*s)*(3*s^2) = -4*S*s^3 := by grind
theorem compact_clock_volume (X U C : Rat) :
 (X+U)*C/2=X*C/2+U*C/2 := by grind
theorem boundary_adjoint_elimination (h μ v c a u q : Rat)
  (h1 : h + v*u = -q) (h2 : c + a*u = 0)
  (hadj : h + μ*c = 0) :
 (v+μ*a)*u = -q := by grind
theorem mean_response_normalization (X S U F p : Rat)
 (h : U*p= -2*X*S) (hup : p*F= -1) :
  2*X*S*F=U := by grind
theorem projected_wave_energy (x q k u s a us : Rat)
  (ha : s*us=x*q*a) :
  s^2*us^2+k^2*u^2*s^2 = x^2*q^2*a^2+k^2*u^2*s^2 := by grind
#print axioms boundary_adjoint_elimination
#print axioms genuine_quartic_shape
end LQG.Continuum.ReggeGowdyMeanAdjoint
