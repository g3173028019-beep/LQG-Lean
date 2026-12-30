import Std

/-! # Two true sign projectors on the original semilattice
Kernel derivative of the slit flow, opposite Jacobi signs, exact
original volume boundary matrix for the projector difference, its
all-M half-state trace, and the hard-cut determinant scale.
See tr-original-extension-projectors.md for the full spectral map,
finite Slater overlap, and high-volume preparations. -/
namespace LQG.Phenomenology.TRExtensionJacobiProjectors
open Lean.Grind Std
variable {R:Type} [Field R] [IsCharP R 0]

/-- Koenigs coordinate w²−1 is simply dilated by r=1/(1+γ²).
Thus inserting successively larger slit times adds exactly, not
just to first order in the Barbero-Immirzi parameter. -/
theorem slit_flow (p q u:R) :
    1+p*((1+q*(u-1))-1)=1+(p*q)*(u-1) := by grind

/-- The derivative of −log(1−ζ(z)ζ(w)) factors into one mode.
a,b are the true square roots in the two disk arguments; after
multiplying by 2ab(a+b) no derivatives or denominators remain. -/
theorem flow_one_mode (a b:R) :
    ((a-1)*b+(b-1)*a)*(a+b)-
       ((a^2-1)*b+(b^2-1)*a)=(a-1)*(b-1)*(a+b) := by grind

/-- The weights of the two transformations are (1−x) and (1+x).
Changing z to −z sends the reciprocal-γ threshold to −ξ. -/
theorem reciprocal_wall (g h x y:R) (gh:g*h=1)
    (gx:(g+1)*x=g-1) (hy:(h+1)*y=h-1) (ng:g+1≠0) : y= -x := by grind

/-- The Jacobi densities at two original labels m,n differ by a
single boundary derivative. Each derivative hypothesis is the
ordinary Legendre degree derivative at the same threshold x. -/
theorem jacobi_boundary (m n x a b c d da db dc dd:R)
    (ha:(1-x^2)*da=m*(x*a-b)) (hb:(1-x^2)*db=m*(a-x*b))
    (hc:(1-x^2)*dc=n*(x*c-d)) (hd:(1-x^2)*dd=n*(c-x*d)) :
    2*(1-x^2)*(db*d+b*dd-da*c-a*dc) =
       (m+n)*((1-x)*(a+b)*(c+d)-(1+x)*(a-b)*(c-d)) := by grind

/-- The cutoff trace is exactly (1−P_M(ξ)²)/2 for all cutoffs,
including zero. The half-state limit is NOT a trace-class claim. -/
def twiceTrace (p:Nat→R) : Nat→R
| 0=>0
| n+1=>twiceTrace p n+p n^2-p (n+1)^2

theorem true_prefix (p:Nat→R) (p0:p 0=1) (m:Nat) :
    twiceTrace p m=1-p m^2 := by
  induction m with
  | zero=>simp only [twiceTrace,p0];grind
  | succ m ih=>simp only [twiceTrace,ih];grind

/-- Universal geometric scaling in the M-particle finite Gram
determinants: Jacobian M, weight M and squared Vandermonde M(M−1). -/
theorem slater_scaling (m:Nat) : m+m+m*(m-1)=m*(m+1) := by
  cases m with
  | zero => decide
  | succ k => simp only [Nat.add_one_sub_one]; grind

/-- In the first projected original site the two postselection
weights are different for every finite positive g. -/
theorem first_probabilities (g A x ph pv:R) (p:A=1+g) (ng:A≠0)
    (wall:A*x=g-1) (h:4*ph=(1-x)^2)
    (v:4*pv=(1-x)*(3+x)) :
    A^2*ph=1 ∧ A^2*pv=1+2*g ∧ 2*(pv-ph)=1-x^2 := by grind

/-- In the far tail, a symmetric-contraction difference of
projections with normalized cross amplitude tending to −1 exchanges
opposite oscillating packets. This is the exact squared error bound. -/
theorem channel_error_bound [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R] (norm cross ε:R)
    (contract:norm≤1) (alignment:cross≤ -1+ε) :
    norm+1+2*cross≤2*ε := by grind
end LQG.Phenomenology.TRExtensionJacobiProjectors
#print axioms LQG.Phenomenology.TRExtensionJacobiProjectors.flow_one_mode
#print axioms LQG.Phenomenology.TRExtensionJacobiProjectors.jacobi_boundary
#print axioms LQG.Phenomenology.TRExtensionJacobiProjectors.true_prefix
#print axioms LQG.Phenomenology.TRExtensionJacobiProjectors.slater_scaling
#print axioms LQG.Phenomenology.TRExtensionJacobiProjectors.first_probabilities
#print axioms LQG.Phenomenology.TRExtensionJacobiProjectors.channel_error_bound
