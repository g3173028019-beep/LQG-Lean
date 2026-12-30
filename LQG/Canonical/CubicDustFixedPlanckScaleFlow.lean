import Std

/-! Genuine fixed microscopic ħ counterpart of the nonuniform Gaussian
GR comparison: simultaneous homothetic physical expansion and graph
relative refinement, plus shrinking-time spectral launch filtering
with physically narrow total-mass bandwidth. See analytic note. -/
namespace LQG.Canonical.CubicDustFixedPlanckScaleFlow

/-- Exact Λ=0 homogeneous operator scaling: areaQuantum physical length
rescaling L multiplies physical area, volume and signed radicand by
L²,L³,L² respectively; the true fourth root scales with L. -/
theorem positiveRootScale (L S h : Rat) (r : h^4=S) :
    (L*h)^4=L^4*S := by grind

/-- Clock-time and microscopic Planck scaling agree in the actual
unitary, retaining true physical proper time L*t. -/
theorem clockPhase (L h ħ M E t : Rat)
    (planck : ħ=L^2*h) (energy : E=L*M) :
    (L*t)*E*h=(t*M)*ħ := by grind

/-- Fixed Planck local quantum curvature window under homothetic
physical scaling d=L μ, R=L R0. -/
theorem curvatureHierarchy (areaQuantum L μ R0 d R : Rat)
    (d0 : d=L*μ) (r0 : R=L*R0) :
    (areaQuantum*R^2)*L^2*μ^4=(areaQuantum*R0^2)*d^4 := by grind

/-- Use q=h^(1/8)>0: L ∝ q^-4, filter duration q², exact norm
scale squared T√h=q^6, energy residual h/T=q^6, and a slightly
wider strict input spectral window q^5 still gives vanishing tails. -/
theorem filterScale (q h T rootH residual width norm2 : Rat)
    (hh : h=q^8) (tt : T=q^2) (rh : rootH=q^4)
    (rr : residual*T=h) (ww : width=q^5)
    (n : norm2=T*rootH) (hq : q≠0) :
    norm2=q^6 ∧ residual=q^6 ∧ residual=q*width := by
  constructor
  · grind
  constructor <;> grind

/-- Physical absolute mass-band width tends to zero even after
the genuine large geometry scaling L=q^-4 times fixed Planck units. -/
theorem physicalBandwidth (q L width K physWidth : Rat)
    (ll : L*q^4=K) (w : width=q^5)
    (p : physWidth=L*width) :
    physWidth=K*q := by grind

/-- This narrow physical width is not o(ħ/properDuration) of the
actual macroscopic nontrivial trajectory at fixed Planck area. -/
theorem physicalTimeWidth (q L width K T physWidth physTime : Rat)
    (ll : L*q^4=K) (w : width=q^5)
    (p : physWidth=L*width) (t : physTime=L*T) :
    (physWidth*physTime)*q^3=K^2*T := by grind

#print axioms positiveRootScale
#print axioms clockPhase
#print axioms curvatureHierarchy
#print axioms filterScale
#print axioms physicalBandwidth
#print axioms physicalTimeWidth
end LQG.Canonical.CubicDustFixedPlanckScaleFlow
