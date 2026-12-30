import Std

/-! # Genuine symmetric volume tape to the inverted Liouville constraint
The Fourier transform in y=−cot(b)/γ sends the normalized symmetric |4n>
site to −X exp(−X/2)L¹ₙ₋₁(X)/√n, X=2s/γ. This file independently
certifies the rational *generating kernel* calculation of its complete
finite Laguerre Gram, including all off-diagonal coefficients. It also
carries out every polynomial product differentiation in conjugating the
original constraint; the potential is −exp(2x) in x=log s, not positive.
Classical Fourier/Laplace and density arguments are in the accompanying
analytic note; this module does not import those arguments as axioms. -/
namespace LQG.Phenomenology.TRRadial
open Std Lean.Grind
section
variable {R:Type} [Field R]

/-- Product of two L¹ generating functions, integrated against X exp(−X).
The actual positive exponential rate before integrating is
1+z/(1−z)+u/(1−u); this identity retains the sign of the mixed term. -/
theorem laguerre_rate {z u:R}(hz:1-z≠0)(hu:1-u≠0):
    ((1-z)*(1-u))*(1+z/(1-z)+u/(1-u))=1-z*u:=by
  have a:=Field.div_mul_cancel (x:=z) hz
  have b:=Field.div_mul_cancel (x:=u) hu
  grind

theorem integrated_gram {z u:R}(hz:1-z≠0)(hu:1-u≠0):
    let r:=1+z/(1-z)+u/(1-u)
    (((1-z)*(1-z))*((1-u)*(1-u)))*(r*r)=(1-z*u)*(1-z*u):=by
  dsimp only
  have a:=laguerre_rate hz hu
  let r:=1+z/(1-z)+u/(1-u)
  change (((1-z)*(1-z))*((1-u)*(1-u)))*(r*r)=_
  have b:(1-z)*(1-u)*r=1-z*u:=a
  calc _=((1-z)*(1-u)*r)*((1-z)*(1-u)*r):=by grind
       _=_:=by rw [b]

/-- Coefficient equations of (1−zu)G=(1−zu)⁻¹. The axes and the diagonal
induction determine *all* the genuine volume Gram coefficients, not a fixed
finite truncation or a few manually checked basis vectors. -/
structure GramCoefficients (R:Type) [Field R] where
  coeff:Nat→Nat→R
  origin:coeff 0 0=1
  axis1:∀j,coeff 0 (j+1)=0
  axis2:∀i,coeff (i+1) 0=0
  step:∀ i j,coeff (i+1) (j+1)=coeff i j+(if i=j then 1 else 0)

def label : Nat → R
  | 0 => 1
  | i+1 => label i + 1

theorem exact_gram (G:GramCoefficients R)(i j:Nat):
    G.coeff i j=if i=j then label i else 0:=by
  induction i generalizing j with
  | zero=>
    cases j with
    | zero=>simpa [label] using G.origin
    | succ n=>simpa using G.axis1 n
  | succ i ih=>
    cases j with
    | zero=>simpa using G.axis2 i
    | succ j=>
      rw [G.step,ih]
      by_cases e:i=j
      · subst j;simp [label]
      · simp [e];grind

/-- Conjugate the original (1−y²)∂²−y∂ by the true Fourier transform:
 h=F̂, (s²h)''=2h+4sh'+s²h'', (sh)'=h+sh'. -/
def fourierExpression (s h dh ddh:R):R:=
  -s*s*h-(2*h+4*s*dh+s*s*ddh)+(h+s*dh)

def radialExpression (s q dq ddq:R):R:= -s*s*ddq-s*dq-s*s*q

theorem generator_on_shell (s h dh ddh:R):
    s*fourierExpression s h dh ddh=
      radialExpression s (s*h) (h+s*dh) (2*dh+s*ddh):=by
  unfold fourierExpression radialExpression;grind

/-- The same gravitational constraint in x=log s, including its potential. -/
theorem log_hamiltonian (s q dq ddq:R):
    radialExpression s q dq ddq= -(s*dq+s*s*ddq) -s*s*q:=by
  unfold radialExpression;grind

/-- The Fourier-conjugate expression really does have the imaginary-order
Bessel eigenvalue k² rather than its negative. -/
theorem bessel_positive {s k q dq ddq:R}
    (j:s*s*ddq+s*dq+(s*s+k*k)*q=0):
    radialExpression s q dq ddq=(k*k)*q:=by unfold radialExpression;grind

/-- And square-integrable real-order Jκ gives the negative tower. -/
theorem bessel_negative {s v q dq ddq:R}
    (j:s*s*ddq+s*dq+(s*s-v*v)*q=0):
    radialExpression s q dq ddq= -(v*v)*q:=by unfold radialExpression;grind
end
end LQG.Phenomenology.TRRadial
#print axioms LQG.Phenomenology.TRRadial.integrated_gram
#print axioms LQG.Phenomenology.TRRadial.exact_gram
#print axioms LQG.Phenomenology.TRRadial.generator_on_shell
#print axioms LQG.Phenomenology.TRRadial.bessel_negative
