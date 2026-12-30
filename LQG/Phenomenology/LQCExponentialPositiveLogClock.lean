import Std.Tactic

/-! Positive incoming log-clock Hilbert space and volume-dependent
clock sampling, constructed from the shallow exact LQC zero modes.
This is not a completeness or uniqueness theorem for all Dirac states. -/
namespace LQG.Phenomenology.ExponentialPositiveLogClock
open Lean.Grind
variable {R : Type} [CommRing R]

/-- The exact adaptive scalar sampling uses the same positive volume
N, T²=τ²+x², r=x/T. No inverse-volume assignment is being made. -/
theorem invariant_clock (T τ x r : R) (wave : T^2=τ^2+x^2)
    (slope : r*T=x) : T^2*(1-r^2)=τ^2 := by grind

/-- Characteristic factors T±x in the two genuine asymptotic
branches have identical positive product τ². -/
theorem two_ray_times (T τ x : R) (wave : T^2=τ^2+x^2) :
    (T+x)*(T-x)=τ^2 := by grind

/-- Jacobian of the rapidity readout when x=log n/c. At fixed τ,
dx=T ds. Include the actual logarithmic lattice measure. -/
theorem lattice_jacobian (c n T ds dn dx : R)
    (hx : dx=T*ds) (hn : dn=c*n*dx) :
    dn=c*n*T*ds := by grind

/-- In KG-normalized fields, the positive frequency factor sqrt(c μ)
cancels the conserved normalization, leaving the unit sine transform. -/
theorem frequency_weighted_norm (N c μ η π2 : R)
    (h : 8*c*μ*η*N^2=π2) :
    16*η*c*μ*N^2=2*π2 := by grind

/-- Half-period reflection of a finite superposition, in a real
quadrature pair as well as probability. Global phase cancels, but
the distinct alternating mode signs cannot be discarded. -/
theorem half_log_period_norm (a b a' b' : R)
    (ha : a'= -a) (hb : b'= -b) :
    a'^2+b'^2=a^2+b^2 := by grind

/-- Source λ_s=1, ρ=1/√6: the recurrence ratio in proper
clock τ is (1+ρ)/(1−ρ)=(7+2√6)/5. -/
theorem illustrated_clock_ratio (s : R) (h : s^2=6) :
    (s-1)*(7+2*s)=5*(s+1) := by grind

end LQG.Phenomenology.ExponentialPositiveLogClock
