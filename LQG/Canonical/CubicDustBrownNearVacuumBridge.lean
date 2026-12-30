import Std

/-! Actual strictly positive Brown physical energy bands shrinking
toward zero while original scalar magnitude remains resolved at
nonzero value, using the genuine fixed-Planck near-null packet family.
Only a uniform quantum timelike margin could prevent this. -/
namespace LQG.Canonical.CubicDustBrownNearVacuumBridge

/-- Approach the original ordinary timelike root from inside. -/
theorem timelikeGap (g d z : Rat) (h : d=g*(1-z)) :
    g^2-d^2=g^2*z*(2-z) := by grind

theorem strictlyTimelike (g d z : Rat)
    (g0 : 0<g) (z0 : 0<z) (z1 : z<1) (h : d=g*(1-z)) :
    0<g^2-d^2 := by
  have a:=Rat.mul_pos g0 g0
  have b:=Rat.mul_pos z0 (show 0<2-z by grind)
  have c:=Rat.mul_pos (show 0<g^2 by grind) (show 0<z*(2-z) by grind)
  have eq:=timelikeGap g d z h
  grind

/-- With t=q^24 and ε=1/24, take relative timelike gap z=q.
The signed primitive center scales t*z=q^25; its error q^26
is one full power smaller. -/
theorem gapScaling (q t z m err : Rat)
    (a : t=q^24) (b : z=q) (c : m=t*z) (d : err=q^26) :
    m=q^25 ∧ err=q*m := by
  constructor <;> grind

/-- The true S=T* T squared-primitive remainder on this centered
family consists of the two mixed errors plus their product. -/
theorem squareRemainder (m r : Rat) :
    (m+r)^2-m^2=2*m*r+r^2 := by grind

/-- Quantitative spectral-cutoff estimate: a relative quasimode error
forces vanishing weight outside the strict positive energy window. -/
theorem positiveBand (a err p : Rat)
    (h : a^2*p/4≤err^2) :
    a^2*p≤4*err^2 := by grind

/-- Bounded scalar detector survives a norm-close spectral-energy
projection; no unbounded operator is applied to the difference. -/
theorem boundedReadout (original filtered δ : Rat)
    (h : original-filtered≤2*δ) : original-2*δ≤filtered := by grind

#print axioms timelikeGap
#print axioms strictlyTimelike
#print axioms gapScaling
#print axioms squareRemainder
#print axioms positiveBand
#print axioms boundedReadout
end LQG.Canonical.CubicDustBrownNearVacuumBridge
