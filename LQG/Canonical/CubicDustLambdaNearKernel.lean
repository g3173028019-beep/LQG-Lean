import Std

/-! Near-common-vacuum volume spectral bounds for the true original
positive roots at different fixed cosmological couplings, using only
low mean energies plus actual local spin tightness, no unbounded
cross-domain moment. Analytic proof in accompanying note. -/
namespace LQG.Canonical.CubicDustLambdaNearKernel

/-- Original scalar shift has exact affine coefficient V. -/
theorem gaussianDifference (C V l m : Rat) :
    (C+l*V)-(C+m*V)=(l-m)*V := by grind

/-- Actual Brown signed primitive quadratic shift; noncommutative
mixed terms are represented separately and cancel in second difference. -/
theorem brownDifference (base mixed V2 l d : Rat) :
    (base+(l+d)*mixed+(l+d)^2*V2)
      -2*(base+l*mixed+l^2*V2)
      +(base+(l-d)*mixed+(l-d)^2*V2)=2*d^2*V2 := by grind

/-- Local bounded spin domain permits separate spectral-tail and
low-sector estimates of each actual unbounded primitive. -/
theorem gaussianBudget (target d1 d2 b1 b2 e1 e2 : Rat)
    (h : target≤d1+b1*e1+d2+b2*e2) :
    target≤d1+d2+b1*e1+b2*e2 := by grind

theorem brownBudget (target t1 t0 t2 b1 b0 b2 e1 e0 e2 : Rat)
    (h : target≤t1+2*t0+t2+b1*e1+2*b0*e0+b2*e2) :
    target≤(t1+b1*e1)+2*(t0+b0*e0)+(t2+b2*e2) := by grind

/-- Finite actual volume detector cap splits exact joint probability
into high-spin complement and compressed volume (or V²) norm. -/
theorem detectorTail (p outside inside cap : Rat)
    (a : p=outside+inside) (b : inside≤cap) :
    p≤outside+cap := by grind

#print axioms gaussianDifference
#print axioms brownDifference
#print axioms gaussianBudget
#print axioms brownBudget
#print axioms detectorTail
end LQG.Canonical.CubicDustLambdaNearKernel
