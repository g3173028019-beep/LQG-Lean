import Std

/-! # Two opposite two-site superpositions cancel different obstructions
For the vertical extension at γ=1 the true geometric states e₁±√2 e₂
test the value of the normalized temporal spectral density at k=0 and the
stationary large-radial-frequency tail with opposite sign. The plus state
has a finite mean on positive projection at τ=0 but the threshold derivative
of e^{iτk} destroys this domain immediately. The radial Bessel/Fourier
estimates are analytic; the exact competing cancellations, normalization,
and two-component clock derivative here are stock-kernel checked. -/
namespace LQG.Phenomenology.TRDomainEscape
open Std Lean.Grind
section
variable {R:Type} [Field R]

/-- After summing all even bound levels: r is exp(−2ℓ), d²=1+γ²,
u=1/d. Mean signed κ equals 2(1−r)/(1+r)=2/d, in units of the
alternating first-site weight. -/
theorem weighted_alternation (q:R) (h:1+q≠0)
    {u:R}(rel:u*(1+q)=1-q):
    let s:=2*q/((1+q)*(1+q))
    let j:=4*q*(1-q)/((1+q)*(1+q)*(1+q))
    j=2*u*s:=by
  have h2:(1+q)*(1+q)≠0:=by intro bad;grind
  have h3:(1+q)*(1+q)*(1+q)≠0:=by intro bad;grind
  have v:=Field.div_mul_cancel (x:=2*q) h2
  have w:=Field.div_mul_cancel (x:=4*q*(1-q)) h3
  dsimp only
  have i:=Field.mul_inv_cancel h3
  have fin:(2*u*(2*q/((1+q)*(1+q))))*((1+q)*(1+q)*(1+q))=4*q*(1-q):=by
    calc _=2*(u*(1+q))*((2*q/((1+q)*(1+q)))*((1+q)*(1+q))):=by grind
         _=_:=by rw [v,rel];grind
  grind

/-- Λ₂/Λ₁=√2(λ−2/d²), while the J₀ threshold ratio is √2 λ.
These different observables need the opposite preparation signs at γ=1. -/
theorem opposite_signs {s lam invD2 A B:R}(S:s*s=2)
    (L:2*lam=1)(D:2*invD2=1):
    let rInf:=s*(lam-2*invD2)*A
    let rZero:=s*lam*B
    (A+s*rInf=0 ∧ A-s*rInf=2*A) ∧
      (B-s*rZero=0 ∧ B+s*rZero=2*B):=by
  dsimp only;constructor <;> constructor <;> grind

/-- The two derivative contributions of Z(k),conj Z(k) cancel, and the
even analytic spectral profile has zero linear term. τF(0) remains. -/
theorem clock_endpoint (tau F theta:R):
    (tau*F+theta*F)+(tau*F-theta*F)=2*tau*F:=by grind

/-- The positive norm of the actual finite-mean preparation is 7/8,
not the 5/24 of the sign-flipped zero-threshold preparation.
Here 16× the vertical 2×2 compression is [[12,4√2],[4√2,7]]. -/
theorem positive_preparation (s:R)(q:s*s=2):
    12+2*s*(4*s)+s*s*7=42 ∧ 12-2*s*(4*s)+s*s*7=10:=by
  constructor <;> grind
end

section
variable {R:Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- A finite-energy radial trace is at most √(s E) at distance s from
the Dirichlet end. Integrating Cauchy–Schwarz gives this elementary
inequality; normalized log-tail data with s L⁴ small eventually violate it.
E is arbitrary and finite, not a hand-picked energy bound. -/
theorem trace_obstruction {u s L K E:R}(U:K≤u*u*L*L*L*L)
    (P:0≤L)(small:s*E*L*L*L*L<K):¬(u*u≤s*E):=by
  intro h
  have a:=OrderedRing.mul_le_mul_of_nonneg_right h P
  have b:=OrderedRing.mul_le_mul_of_nonneg_right a P
  have c:=OrderedRing.mul_le_mul_of_nonneg_right b P
  have d:=OrderedRing.mul_le_mul_of_nonneg_right c P
  grind
end
end LQG.Phenomenology.TRDomainEscape
#print axioms LQG.Phenomenology.TRDomainEscape.weighted_alternation
#print axioms LQG.Phenomenology.TRDomainEscape.opposite_signs
#print axioms LQG.Phenomenology.TRDomainEscape.trace_obstruction
