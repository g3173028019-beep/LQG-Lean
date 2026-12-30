import Std

/-! Exact finite algebra for the singular weak-curvature limit of
the actual full K-quantized Bianchi-II LRS scattering.
Analytic uniform impulse and delayed-wall proof in the companion note. -/
namespace LQG.Phenomenology.BianchiIIWeakWallSingularScattering
open Std Lean.Grind

-- Exact K_i impulses: K1'=vC−2Q/v, K2'=vC+2Q/v.
theorem wall_sum_derivative (v C q iv : Rat) :
    (v*C-2*q*iv)+(v*C+2*q*iv)=2*v*C := by grind

theorem wall_approx_energy_identity (k v C Q h iv : Rat) :
    2*k*(v*C-2*Q*iv)+4*Q*h =
      2*k*v*C+4*Q*(h-k*iv) := by grind

-- If U=K1+K2, then actual leading volume rate is K1+2K2=2U−K1.
theorem lrs_volume_rate_identity (K1 K2 U : Rat)
    (h:U=K1+K2) : K1+2*K2=2*U-K1 := by grind

theorem limit_wall_impulse (v I : Rat)
    (h:2*((-v)-3*v)= -4*I) : I=2*v := by grind

theorem final_kasner_values (v k1 k2 : Rat) (hv:v≠0)
    (h1:5*v*k1= -v) (h2:5*v*k2=3*v) :
    k1= -(1:Rat)/5 ∧ k2=(3:Rat)/5 := by grind

theorem weak_wall_exponent_ratio (v : Rat) :
    3*(4*v)=4*(3*v) := by grind

theorem massless_kasner_normalization (v Ps kappa : Rat)
    (h:kappa*Ps=6*v*v) :
    25*v*v-(v*v+9*v*v+9*v*v)=kappa*Ps := by grind

end LQG.Phenomenology.BianchiIIWeakWallSingularScattering
#print axioms LQG.Phenomenology.BianchiIIWeakWallSingularScattering.wall_approx_energy_identity
#print axioms LQG.Phenomenology.BianchiIIWeakWallSingularScattering.final_kasner_values
#print axioms LQG.Phenomenology.BianchiIIWeakWallSingularScattering.limit_wall_impulse
