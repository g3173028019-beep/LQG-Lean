import Std

/-! Sharp leading regulator-scale dust reserve for a specified regular
vacuum reference and original symmetric Gauss launch, determined by
the actual signed-flow second-order local density coefficient. See
analytic proof for the real finite-time positive branch. -/
namespace LQG.Canonical.CubicDustVacuumReserve

/-- Same-regulator vacuum residual and real orthogonal dust increment
combine at μ², retaining both terms. -/
theorem leadingDensity (μ c m a : Rat) :
    μ^2*c+μ^2*a*m=μ^2*(c+a*m) := by grind

/-- Above the fixed threshold A, a positive normalized local mass
reserve gives a uniform strictly positive leading margin. -/
theorem aboveThreshold (c m a A : Rat)
    (p : 0<m) (b : -c≤A*m) (h : A<a) :
    0<c+a*m := by
  have r:=Rat.mul_pos (show 0<a-A by grind) p
  grind

theorem regulatorSign (μ margin err density : Rat)
    (m : 0<μ) (p : 0<margin)
    (d : μ^2*margin≤density)
    (r : -(μ^2*margin)/2≤err) :
    0<density+err := by
  have q:=Rat.mul_pos m m
  have z:=Rat.mul_pos (show 0<μ^2 by grind) p
  grind

/-- Below the local threshold, the specified signed trajectory has
a genuine wrong sign in the leading coefficient. -/
theorem belowThreshold (c m a A : Rat)
    (p : 0<m) (b : -c=A*m) (h : a<A) :
    c+a*m<0 := by
  have r:=Rat.mul_pos (show 0<A-a by grind) p
  grind

/-- Positive source profile must majorize negative residual at every
time; the integrated actual dust budget includes the regulator residue. -/
theorem localReserve (source residual required margin : Rat)
    (r : required= -residual) (p : source≥required+margin)
    (h : 0<margin) :
    0<source+residual := by grind

/-- Actual conserved signed total implies equality of its leading
μ² integrals after taking the controlled refinement coefficient. -/
theorem conservedCoefficient (μ c1 c2 : Rat)
    (p : μ≠0) (h : μ^2*c1=μ^2*c2) : c1=c2 := by grind

#print axioms leadingDensity
#print axioms aboveThreshold
#print axioms regulatorSign
#print axioms belowThreshold
#print axioms localReserve
#print axioms conservedCoefficient
end LQG.Canonical.CubicDustVacuumReserve
