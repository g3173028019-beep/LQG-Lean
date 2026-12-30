import LQG.Canonical.CubicDustPlaneCentralFlow

/-! Nonperturbative proper-time crossover on the actual central
Einstein–dust worldline. These exact certificates are distinct from
the fixed-epoch Taylor responses: they control the positive Volterra
kernel, its scattering moments, and the geometric readout. -/
namespace LQG.Canonical.CubicDustLateTidalScattering
open LQG.Canonical.CubicDustPlaneCentralFlow

/-- For x=√(D/z), multiply the three-moment Volterra kernel
by the positive factor 15 x³ z^(3/2). -/
def numerator (x : Rat) : Rat := 6*x^5-10*x^3+4
theorem volterraFactor (x : Rat) :
    numerator x=(x-1)^2*(6*x^3+12*x^2+8*x+4) := by
  unfold numerator;grind
theorem kernelPositive (x : Rat) (hx : 1<x) : 0<numerator x := by
  have h0 : 0<x := by grind
  have h1 : 0<x-1 := by grind
  have h2:=Rat.mul_pos h0 h0
  have h3:=Rat.mul_pos h2 h0
  have hw:=Rat.mul_pos h1 h1
  have hp : 0<6*x^3+12*x^2+8*x+4 := by grind
  have hall:=Rat.mul_pos hw hp
  rw [volterraFactor]
  grind

/-- Exact first moment controlling the O(alpha²) correction to the
late-time Gaussian longitudinal velocity. With x=√D the integrand is
2*x^(-4)*Y1(x); minus the derivative of the displayed tail is that
integrand at every monomial, not only at an endpoint. -/
def slopeTail : Laurent := [(-1,8/15),(-6,-4/45),(-4,2/3),(-3,-8/9)]
theorem slopeIntegral :
    eqC (times (-1) (dx slopeTail)) (times 2 (shift (-4) y1))=true ∧
    atOne slopeTail=2/9 ∧ slopeTail.all (fun t=>decide (t.1<0))=true ∧
    (-(4:Rat)/5)*(2/9)= -(8:Rat)/45 := by decide +kernel

/-- The three independent integrals of the inverse longitudinal
area-squared enter with these coefficients after interchanging the
original nested integrals. At the moving endpoint they cancel exactly. -/
theorem momentEndpoint : (2:Rat)/5-2/3+4/15=0 := by decide +kernel

/-- The independent geometric trace and trace-free readouts.
k=b²/D³, R the invariant central Ricci scalar, p the longitudinal
orthonormal tidal component, q the two transverse ones. -/
theorem physicalTides (k R : Rat) :
    (R/2-k)+2*(k/2)=R/2 ∧
    (R/2-k)-R/6= -2*(k/2-R/6) ∧
    48*(k/2-R/6)^2=(4/3)*(3*k-R)^2 ∧
    (4/3)*(3*k-R)^2+5*R^2/3 = 12*k^2-8*k*R+3*R^2 := by grind
theorem lateWeylNormalization : (12:Rat)/(3/2)^4=64/27 := by decide +kernel

/-- R_G is a ratio of the scattered material mass to the marked
ruler. The finite term from transferred mass is essential: throwing
it away would reverse the sign in this crossover calculation. -/
def common (s : Rat) := 1+(4/15)*s
def massSlope : Rat := -4/3
def longitudinalSlope (s : Rat) := -4/3-(8/45)*s
theorem crossoverSplit (s : Rat) :
    longitudinalSlope s-massSlope*common s=(8/45)*s := by
  unfold longitudinalSlope massSlope common;grind
theorem weakLateBench :
    common (1/4)=16/15 ∧
    ((8/45:Rat)*(1/4))/(common (1/4))^2=5/128 ∧
    (1-(common (1/4))^(-1:Int))^2=1/256 := by decide +kernel

/-- Uniform analytic disk in D*alpha, rather than in alpha. Its
radius does not collapse in the observation variable as D → infinity. -/
theorem scaledAnalyticBounds :
    (1:Rat)/2*(4/15)*(16/9)<1/4 ∧
    (1:Rat)/2*(4/15)*(128/27)<1 ∧
    (1:Rat)-(1/2)*(4/15)>0 := by decide +kernel

#print axioms kernelPositive
#print axioms slopeIntegral
#print axioms physicalTides
#print axioms crossoverSplit
#print axioms weakLateBench
end LQG.Canonical.CubicDustLateTidalScattering
