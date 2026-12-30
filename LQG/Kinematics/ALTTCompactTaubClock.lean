import Std.Tactic

/-! The integrated scalar Hessian and negative trace clock in compact
linearized gravity. Two physical TT polarizations are retained; the
native algebra also verifies the tracefree-deformed two-metric before
its quadratic expansion. Units: 16πG=1. -/
namespace LQG.Kinematics.TTCompactTaubClock
open Lean.Grind
variable {R : Type} [CommRing R]

/-- For an x-orthogonal periodic two-torus metric G, here a,b,c are
its XX,XY,YY entries and u,v,w those of G'. These are the components
of adj(G)G', twice det(G) times the extrinsic endomorphism. -/
def n00 (c b u v : R) := c*u-b*v
def n01 (c b v w : R) := c*v-b*w
def n10 (a b u v : R) := a*v-b*u
def n11 (a b v w : R) := a*w-b*v

theorem determinant_product (a b c u v w : R) :
    n00 c b u v*n11 a b v w-n01 c b v w*n10 a b u v =
      (a*c-b^2)*(u*w-v^2) := by
  unfold n00 n11 n01 n10
  grind

/-- The periodic ADM integration by parts leaves tr(K²)−tr(K)²,
not tr(K²) alone at finite perturbation. -/
theorem trace_difference (A B C D : R) :
    A^2+2*B*C+D^2-(A+D)^2 = -2*(A*D-B*C) := by grind

theorem full_integrated_curvature_numerator (a b c u v w : R) :
    (n00 c b u v)^2+2*(n01 c b v w)*(n10 a b u v)+(n11 a b v w)^2
      -(n00 c b u v+n11 a b v w)^2 =
      -2*((a*c-b^2)*(u*w-v^2)) := by
  rw [trace_difference, determinant_product]

theorem two_polarization_metric (ampl h k : R) :
    (1+ampl*h)*(1-ampl*h)-(ampl*k)^2 = 1-ampl^2*(h^2+k^2) := by grind

theorem two_polarization_gradient (ampl hp kp : R) :
    (ampl*hp)*(-ampl*hp)-(ampl*kp)^2 = -ampl^2*(hp^2+kp^2) := by grind

/-- Twice the ADM momentum supermetric for an isotropic trace m I
plus any traceless symmetric tensor, with independent off-diagonals.
The negative sign is what allows a nontrivial vacuum Taub cone. -/
theorem true_dewitt_kinetic (m a b u v w : R) :
    2*((m+a)^2+(m+b)^2+(m-a-b)^2+2*(u^2+v^2+w^2))-(3*m)^2 =
     2*(a^2+b^2+(a+b)^2+2*(u^2+v^2+w^2))-3*m^2 := by grind

/-- Matter is not substituted for the clock: p_v=3Vm and the
unit-volume quadrature P is fixed by (6V)P²=p_v². -/
theorem integrated_trace_coefficient (m vol : R) :
    3*vol*(3*vol*m^2)=(3*vol*m)^2 := by grind

/-- The actual ADM spatial translation charge for a wave along x. -/
theorem taub_momentum (m a b hp kp : R) :
    (m+a)*hp+(m-a)*(-hp)+2*b*kp=2*(a*hp+b*kp) := by grind

theorem time_shell_factor (p h : R) : p^2-h^2=(p-h)*(p+h) := by grind
theorem time_shell_velocity (p : R) : (p+p)^2=4*p^2 := by grind

/-- From the Wilson pair density (1/2)E³ times dE to the positive
volume-clock frequency w=sqrt(E): the probability polynomial is w^7,
before multiplying by the rigging weight and the clock wave function. -/
theorem volume_frequency_pushforward (w : R) : (w^2)^3*(2*w)=2*w^7 := by grind

#print axioms full_integrated_curvature_numerator
#print axioms true_dewitt_kinetic
#print axioms taub_momentum
#print axioms volume_frequency_pushforward
end LQG.Kinematics.TTCompactTaubClock
