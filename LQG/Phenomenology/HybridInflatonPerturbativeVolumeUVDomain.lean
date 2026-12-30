import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.HybridInflatonPerturbativeVolumeUVDomain
/-! Exact perturbative source transfer coefficients, on-shell first-row
background oscillator, and finite weight arithmetic. The distributional
all-mode convergence and physical data construction are analytic. -/

section Field
variable {R : Type} [Field R] [IsCharP R 0]

theorem exact_forced_row
    (t x y z B tPrev S c : R)
    (h:t*x=B*y-tPrev*z-S*c) :
    t*x+tPrev*z-B*y= -S*c := by grind

theorem original_high_pair_source_factor
    (a ai G Gi rt x y : R)
    (ha:a*ai=1) (hG:G*Gi=1) (h:x=4*G*rt*y) :
    x*Gi*ai/8=rt*ai*y/2 := by grind

theorem independent_tail_response
    (t tm B v0 v1 v2 x0 x1 x2 u0 u1 u2 r0 r1 r2 c w : R)
    (h0:t*v0=B*x0-tm*r0-c*u0)
    (h1:t*v1=B*x1-tm*r1-c*u1)
    (h2:t*v2=B*x2-tm*r2-c*u2) :
    t*(w*v0+w^2*v1-w^3*v2) =
      B*(w*x0+w^2*x1-w^3*x2)
      -tm*(w*r0+w^2*r1-w^3*r2)
      -c*(w*u0+w^2*u1-w^3*u2) := by grind

theorem first_homogeneous_row_elimination
    (beta1 beta2 t f T2 mom pot ai : R)
    (h:t*T2=2*f-ai*(mom+pot)) :
    2*beta1*f-t*beta2*T2 =
       2*(beta1-beta2)*f+beta2*ai*(mom+pot) := by grind

theorem on_shell_background_first_slice
    (g pi beta1 beta2 M mom pot f T2 t a ai : R)
    (ha:a*ai=1) (a0:a=12*pi*g)
    (h:t*T2=2*f-ai*(mom+pot)) :
    M*f-beta1*(16*pi^2*g^2*(2*beta1*f-t*beta2*T2)
      +4*pi*g*beta1*(3*mom+pot))/2
    =(M-16*pi^2*g^2*beta1*(beta1-beta2))*f
      -2*pi*g*beta1*((3*beta1+beta2/3)*mom+(beta1+beta2/3)*pot) := by grind

theorem first_response
    (t v a ai rt A : R)
    (ha:a*ai=1) (h:t*v= -rt*ai*A/2) :
    2*a*t*v= -rt*A := by grind

end Field

section Weight

theorem created_pair_actual_energy
    (E w : Nat) : E+w+w=E+2*w := by omega

theorem square_weight_exponent (s : Int) :
    -2-2*s+2= -2*s := by omega

theorem integral_tail_power (s : Int) :
    (-2-2*s+2)+1=1-2*s := by omega

theorem critical_log_exponent :
    (-2-1+2:Int)= -1 := by decide

end Weight

#print axioms original_high_pair_source_factor
#print axioms independent_tail_response
#print axioms on_shell_background_first_slice
end LQG.Phenomenology.HybridInflatonPerturbativeVolumeUVDomain
