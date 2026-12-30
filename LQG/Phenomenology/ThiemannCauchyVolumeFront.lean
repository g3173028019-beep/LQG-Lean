import Std

/-! # Exact finite-volume front of an unprojected wave, not a positive universe
A radial Laplace probe is a geometric original tape of amplitudes
sqrt(n) q^(n−1). On the signed Cauchy interval it splits into two such
probes under translations in x=asinh p. Here the radial-parameter wave
equation, true geometric-tail probability and the universal normalized
front scale are checked. Physical positive evolution has no such
norm blow-up. Full Hilbert-space proof in tr-cauchy-volume-front.md. -/
namespace LQG.Phenomenology.TRCauchyVolumeFront
open Lean.Grind Std
variable {R:Type} [Field R]

/-- In g_p(s)=s exp(−p s), after removing the common exponential,
the original H=−s²∂s²−s∂s−s² equals −[(1+p²)∂p²+3p∂p+1]. -/
theorem original_laplace_transport (p s:R) :
    -s^2*(p^2*s-2*p)-s*(1-p*s)-s^2*s =
     -(1+p^2)*s^3-3*p*(-s^2)-s := by grind

/-- Reparametrize p=sinh x and multiply the probe wave by cosh x.
The apparent drift becomes the product derivative of a free wave. -/
theorem true_flattening (p c g g₁ g₂:R) (hyper:c^2=1+p^2) :
    c*g+2*p*(c*g₁)+c*(p*g₁+c^2*g₂)=c*((1+p^2)*g₂+3*p*g₁+g) := by grind

/-- Area of a particular geometric wavefront relative to a volume
window: exact for every integer M, not just its continuum gamma tail. -/
def idx {R:Type} [Field R] : Nat→R
  | 0=>0
  | n+1=>idx n+1

def prefixMass (v:R) : Nat→R
  | 0=>0
  | n+1=>prefixMass v n+(1-v)^2*(idx n+1)*v^n

theorem genuine_window (v:R) (M:Nat) :
    prefixMass v M + v^M*(1+idx M*(1-v))=1 := by
  induction M with
  | zero=>simp [prefixMass,idx] <;> grind
  | succ n ih=>simp only [prefixMass,idx,Semiring.pow_succ]; grind

/-- v=q² with q=(γp−1)/(γp+1); decay=1−v.
On the disappearing left-going geometric probe, p=sinh(ℓ−|u|)→0.
This is why the observed finite volume is rescaled by 4γp, not p². -/
theorem true_window_scale (g p q decay:R) (qdef:(1+g*p)*q=g*p-1)
    (D:decay=1-q^2) : (1+g*p)^2*decay=4*g*p := by grind

/-- The normalized carrier tends to the alternating tape θ=π.
The actual density and Hubble symbols there differ from a physical
positive-state de Sitter transition. -/
theorem alternating_readout (g:R) :
   (2*(1-3*g)+8*g*(-1)-2*(1+g)*(2*(-1:R)^2-1))= -16*g ∧
   2*(0:R)*((1+g)*(-1)-g)=0 := by constructor <;> grind

end LQG.Phenomenology.TRCauchyVolumeFront
#print axioms LQG.Phenomenology.TRCauchyVolumeFront.original_laplace_transport
#print axioms LQG.Phenomenology.TRCauchyVolumeFront.true_flattening
#print axioms LQG.Phenomenology.TRCauchyVolumeFront.genuine_window
#print axioms LQG.Phenomenology.TRCauchyVolumeFront.true_window_scale
