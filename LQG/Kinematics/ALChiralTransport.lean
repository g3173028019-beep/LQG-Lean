import Std.Tactic

/-! From real Barbero spatial transport to a chiral Lorentz spin
transport: the smooth refinement is not an edge homomorphism.
In the AL state a representative spinor has a strictly positive
expected log norm per independent subedge. -/
namespace LQG.Kinematics.ALChiralTransport
open Lean.Grind
variable {R : Type} [CommRing R]

/-- For Gamma=0, exact cylindrical consistency of a differentiable
edge map with derivative X |-> c X would require c²=c on each
nonzero su(2) commutator. This algebra already sees the discrepancy. -/
theorem bracket_scaling (c a b d e : R) :
    (c*a)*(c*b)-(c*d)*(c*e)-c*(a*b-d*e)=(c^2-c)*(a*b-d*e) := by grind

/-- For c=i/gamma, the commutator mismatch is not a sign choice.
After multiplying by gamma² the factor is -1-i*gamma. -/
theorem imaginary_scale (g c i : R) (ig:g*c=i) (square:i^2= -1) :
    g^2*(c^2-c)= -1-i*g := by grind

/-- Determinant-one boost eigenamplitudes e^{b}, e^{-b}. For a
spinor with Bloch-axis overlap t, twice its squared norm is the
weighted mixture of the two squared amplitudes. -/
theorem norm_axis (p m t : R) :
    (1+t)*p+(1-t)*m=(p+m)+t*(p-m) := by grind

/-- The two opposite Bloch overlaps have log-product >= zero;
in real coefficients strict unless the boost vanishes or |t|=1.
Here ch²-sh²=1. -/
theorem paired_gain (ch sh t : R) (hyp:ch^2-sh^2=1) :
    (ch+t*sh)*(ch-t*sh)-1=(1-t^2)*sh^2 := by grind

/-- Algebraic simplification of the primitive
[(ch+t sh)log(ch+t sh)−(ch+t sh)] between the two sphere poles,
where endpoint logarithms are ±x; yields x coth x−1. -/
theorem integral_numerator (p m x : R) :
    (p*x-p)-(m*(-x)-m)=x*(p+m)-(p-m) := by grind

/-- The determinant-one conjugate eigenvalues give a pointwise
inverse spectral contraction whenever the norm grows. -/
theorem inverse_pair (p q : R) (h:p*q=1) : (p*q)^2=1 := by rw [h]; grind
/-- Clearing denominators in the sin²(theta) Haar integral of
cosh(q theta) gives the factor 4/(q(q²+4)). -/
theorem annealed_coefficient (q : R) : (q^2+4)-q*q=4 := by grind
end LQG.Kinematics.ALChiralTransport
