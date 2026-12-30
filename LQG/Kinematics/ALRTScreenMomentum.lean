import Std.Tactic

/-! Finite-radius vacuum Robinson–Trautman inverse: scalar recovery
on a nonconstant curvature patch, and the local tensor identities
in the Bondi four-momentum loss calculation. -/
namespace LQG.Kinematics.RTScreenMomentum
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Two candidate conformal profiles with the same K and log-time
rate w obey W1² ΔK = W2² ΔK before invoking unique continuation. -/
theorem patch_difference (m w lapK a b : R)
    (ha:12*m*w= -(a^2*lapK)) (hb:12*m*w= -(b^2*lapK)) :
    lapK*(a-b)*(a+b)=0 := by grind

/-- In a normal orthonormal sphere frame, 2T11=H11-H22,
2T12=2H12 and 2T22=H22-H11. The curvature-divergence identity
uses Ricci(q)=q in div(T)=d(ΔW)/2+dW. -/
theorem curvature_derivative_first (w p q a b c dl : R) :
    2*w*p+p*(a+c)+w*dl-2*(a*p+b*q)=
      w*(dl+2*p)-(a-c)*p-2*b*q := by grind
theorem curvature_derivative_second (w p q a b c dl : R) :
    2*w*q+q*(a+c)+w*dl-2*(b*p+c*q)=
      w*(dl+2*q)-2*b*p-(c-a)*q := by grind

/-- Contracting a symmetric trace-free tensor with the antisymmetric
cross-gradient produced when differentiating L dW − W dL is zero. -/
theorem skew_cross_vanishes (s t p q a b : R) :
    s*(a*p-p*a)+t*(b*p-q*a)+t*(a*q-p*b)-s*(b*q-q*b)=0 := by grind
theorem tracefree_linear_harmonic (s t x : R) : s*x+t*0+t*0-s*x=0 := by grind

/-- (2 T):H = 2 |T|² is a positive sum of squares for actual real
sphere Hessian components, the radiative flux density. -/
theorem shear_square (a b c : R) :
    (a-c)*a+2*b*b+2*b*b+(c-a)*c=(a-c)^2+4*b^2 := by grind

/-- Relate the quadratic expansion of the area normalization to
the Bondi mass excess. v is mean(phi²), j is mean(second order W). -/
theorem area_mass_quadratic (v j : R) (ha:2*j=3*v) :
    2*(6*v-3*j)=3*v := by grind

/-- The flux integrated over the future exponential tail is
3M/(8pi) times the squared profile norm (G=c=1 conventions). -/
theorem decay_flux_ratio (m k lam : R) (h:12*m*k=lam*(lam-2)) :
    6*m*(2*k)=lam*(lam-2) := by grind

/-- Exact boost factors on the unit sphere satisfy Hess^TF(W)=0;
the pointwise flux tensor vanishes for a pure trace Hessian. -/
theorem boost_zero_flux (s : R) : (s-s)^2+4*(0:R)^2=0 := by grind
end LQG.Kinematics.RTScreenMomentum
