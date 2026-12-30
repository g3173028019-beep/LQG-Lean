import Std

namespace LQG.Canonical.ImprovedDustMacroscopicPropagation

/-- Off zero the signed-volume Hamiltonian sends x^p to a multiple
of x^(p-1). This is the indicial polynomial, not an endpoint choice. -/
theorem volumeIndicial (p : Rat) :
    (2*p+1)*(2*p-1) = 4*p^2-1 := by grind

def dxNumerator (r F dF : Rat) : Rat := -F + 2*r*dF
def dxxNumerator (r F dF ddF : Rat) : Rat :=
  5*F - 8*r*dF + 4*r^2*ddF

/-- In r=2 sqrt(x), f=r^(-1/2)F, these are the two
x-derivative numerators. Substitution into -x f''-f'+f/(4x)
cancels the first derivative and fixes the *critical* potential. -/
theorem radialConjugation (r F dF ddF : Rat) :
    -(dxxNumerator r F dF ddF) - 4*(dxNumerator r F dF) + 4*F =
      3*F - 4*r^2*ddF := by
  unfold dxNumerator dxxNumerator
  grind

/-- Exact centered second difference in the degree-four jet of
the sandwiched argument g=sqrt(x) f, before dividing by mesh². -/
def jet (a b c d e h : Rat) : Rat := a+b*h+c*h^2+d*h^3+e*h^4
theorem centeredJet (a b c d e h : Rat) :
    jet a b c d e h - 2*a + jet a b c d e (-h) =
      2*c*h^2 + 2*e*h^4 := by
  unfold jet
  grind

/-- Add squared differences on an outward linear ramp, in integral
units. At half-offset parity couples the two equal central values. -/
def rampCost (step : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => rampCost step n + step^2

theorem rampCost_eq (step n : Nat) : rampCost step n = n*step^2 := by
  induction n with
  | zero => simp [rampCost]
  | succ n ih => simp [rampCost, ih, Nat.succ_mul]

theorem halfOffsetThroat (step n : Nat) :
    rampCost step n + rampCost step n = 2*(n*step^2) := by
  simp only [rampCost_eq]
  omega

/-- e=E delta/(2A); the numerator and denominator of
(1+q²)/(1-q²) at q=(1-e)/(1+e). The delta correction to the
sharp focusing volume follows without cancelling a zero factor. -/
theorem focusingPacket (e : Rat) :
    (1+e)^2+(1-e)^2 = 2*(1+e^2) ∧
    (1+e)^2-(1-e)^2 = 4*e := by
  constructor <;> grind

end LQG.Canonical.ImprovedDustMacroscopicPropagation
