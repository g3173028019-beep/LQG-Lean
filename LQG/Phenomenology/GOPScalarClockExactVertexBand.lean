import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.GOPScalarClockExactVertexBand

/-!
Finite algebra for the original scalar-clock model's vertex operator.
No infinite-dimensional spectral or semiclassical theorem is asserted here.
See notes/phenomenology/gop-scalar-clock-exact-vertex-band.md.
-/

section Field
variable {R : Type} [Field R]

/-- Exact original normalization, without identifying radius and graph coordinate. -/
def originalC (rS b c a u v w D : R) : R :=
  rS-b*c+b*(a*(u+w-2*v)+D*v)

/-- At a fixed triad diagonal, this affine shift gives the original C operator. -/
theorem affine_vertex_band (rS b c a u v w D : R) :
    originalC rS b c a u v w D =
      rS-b*c+b*a*u+b*a*w+b*(D-2*a)*v := by
  unfold originalC
  grind

/-- The plane-wave hopping coefficient at the two real band endpoints. -/
theorem free_lower_endpoint (a v : R) :
    a*((-v)+(-v)-2*v) = -4*a*v := by grind

theorem free_upper_endpoint (a v : R) :
    a*(v+v-2*v) = 0 := by grind

/-- x_{j+1}=x_j+Delta; the inverse-diagonal area derivative has exact midpoint. -/
theorem area_difference_midpoint (x d : R) :
    (x+d)*(x+d)-x*x = d*(2*x+d) := by grind

/-- Relation of literal displayed b=j Delta to x=b+x0. -/
theorem radius_coordinate_normalizations (b x0 lambda c : R) :
    (b+x0)*(lambda-c) - b*(lambda-c) = x0*(lambda-c) := by grind

/-- Symbol relation in denominator-cleared form. Here s=mu/R, u=sin²(theta/2). -/
theorem local_symbol_threshold_cleared (s q u lam : R)
    (h : q*s*s*lam = q-u*s*s) :
    (q*lam+u)*s*s=q := by grind

/-- Two spectral affine transformations have different vertex labels if x0 is not zero. -/
theorem c_ray_offset (rS b x0 c l : R) :
    (rS-(b+x0)*c+(b+x0)*l)-(rS-b*c+b*l)=x0*(l-c) := by grind

/-- A centered second difference annihilates affine envelopes exactly. -/
theorem centered_second_difference_affine (m v : R) :
    (v+m)+(v-m)-2*v=0 := by grind

/-- On a quadratic envelope the second difference scales quadratically with the step. -/
theorem centered_second_difference_quadratic (x d : R) :
    (x+d)*(x+d)+(x-d)*(x-d)-2*x*x=2*d*d := by grind

/-- Dimensionless expressions compare both types of residual at R=N³,
    without pretending that arbitrary fields admit real cube roots. -/
theorem cubic_width_balance_cleared (N : R) :
    N*N*N = N*(N*N) := by grind

/-- Factor the inverse-square variation numerator. -/
theorem inverse_square_difference (p q : R) :
    q*q-p*p=(q-p)*(q+p) := by grind

/-- Compact free local spectrum uses a negative discrete kinetic term. -/
theorem plane_wave_symbol_cleared (a c s : R) (h : c=1-2*s) :
    a*(2*c-2) = -4*a*s := by grind

/-- Summation-by-parts boundary commutator on an individual off-diagonal edge. -/
theorem diagonal_commutator_edge (a u v p q : R) :
    a*p*v-a*q*v = a*(p-q)*v := by grind

end Field

/-- Concrete physical ray illustrates l > rS - b c despite negative l. -/
theorem positive_ray_example :
    (1:Rat)+( (-20:Rat)-1)/100 = (79:Rat)/100 := by decide +kernel

theorem ray_example_above_band :
    (1:Rat)-100 < (-20:Rat) := by decide +kernel

/-- R=N³ scaling: potential spread N/R equals discrete curvature N^-2. -/
theorem width_balance_example :
    (10:Rat)/1000 = 1/(10*10) := by decide +kernel

/-- Original coefficient's inverse-square asymptotic normalization.
    The leading difference of real powers is (4 rho/3) mu^(-1/3);
    only the rational prefactor is computed here. -/
theorem thiemann_inverse_leading_prefactor :
    (729:Rat)/4096 * (4/3)*(4/3)*(4/3)*(4/3)*(4/3)*(4/3)=1 := by
  decide +kernel

theorem symmetric_hopping_width :
    (4:Rat)*(1/4)=1 := by decide +kernel

end LQG.Phenomenology.GOPScalarClockExactVertexBand
