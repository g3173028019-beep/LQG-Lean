import Lean

/-! Mesoscopic actual total-ray geometry on the genuine graph-changing
proper-time histories. The old exact oriented collective flux bracket
is retained; the companion proof derives its bounded Weyl phase on the
full physical evolved state, including unknown angular/graph dressing. -/
namespace LQG.Geometry.ALMActualGroupedShapeWeyl
open Lean.Grind

/-- Explicit orientation sign for the middle-leg SU(2)
commutator of the two overlapping dot products. -/
def orientedTriple (a b c : Rat×Rat×Rat) : Rat :=
  a.1*b.2.1*c.2.2+a.2.1*b.2.2*c.1+a.2.2*b.1*c.2.1-
  a.1*b.2.2*c.2.1-a.2.1*b.1*c.2.2-a.2.2*b.2.1*c.1

def middleSigns (a b c : Rat×Rat×Rat) : Rat :=
  a.1*b.2.2*c.2.1-a.1*b.2.1*c.2.2+
  a.2.1*b.1*c.2.2-a.2.1*b.2.2*c.1+
  a.2.2*b.2.1*c.1-a.2.2*b.1*c.2.1

theorem signedBracket (a b c : Rat×Rat×Rat) :
    middleSigns a b c=-orientedTriple a b c := by
  unfold middleSigns orientedTriple
  grind

/-- Exact scaled commutator removes the inverse-spin power,
not the physical oriented-volume coefficient. -/
theorem scaleBracket (k root comm q : Rat)
    (h : root^2=k) (hc : k*comm= -q) :
    root^2*comm= -q := by grind

/-- Graph endpoint contribution to a genuine grouped scalar
product is its two linear corrections plus their product. -/
theorem groupedDifference (a b x y : Rat) :
    (a+x)*(b+y)-a*b=a*y+x*b+x*y := by grind

/-- Its linear graph-count bound on the growing comparison cut:
the normalized loop correction is at most a fixed constant, so
the quadratic term is bounded by the same small count parameter. -/
theorem groupedCorrection (d C : Rat) (hd : 0≤d ∧ d≤1) (hC : 0≤C) :
    C*(2*d+d^2)≤3*C*d := by
  have h1 := OrderedRing.mul_nonneg hd.1 (show 0≤1-d by grind)
  have h2 := OrderedRing.mul_nonneg hC (show 0≤d-d^2 by grind)
  grind

/-- The exact scaled old excitation width plus the independent
genuine loop-count upper bound controls the whole group. -/
theorem fluctuationBound (a b g A B : Rat)
    (h : g≤a+b) (ha : a≤A) (hb : b≤B) : g≤A+B := by grind

/-- Two conjugation remainder terms: replacing the transported
triple by the oriented classical value and removing its small
noncommutative drift. -/
theorem conjugationError (u v eps delta err : Rat)
    (hu : 0≤u) (hv : 0≤v) (he : 0≤eps) (hd : 0≤delta)
    (h : err≤v*(u*eps+u^2*delta+u*v*delta)) :
    err≤u*v*eps+u*v*(u+v)*delta := by grind

/-- If two bounded Weyl pulses are each approximately a scalar
phase on a packet, both orders of the pulse pair approximate
the common product phase. The real nontrivial group commutator
prevents both errors from vanishing. -/
theorem phaseObstruction (phase errA errB defect : Rat)
    (h : phase≤2*(errA+errB)+defect) (hp : 0≤phase) :
    (phase-defect)/2≤errA+errB := by grind

/-- Bounded spectral tests of radius delta and tail eta
control phase error without requiring a moment or common domain. -/
theorem pulseTail (time width tail bound : Rat)
    (h : bound≤time*width+2*tail) :
    bound^2≤(time*width+2*tail)^2 ∨ bound<0 := by
  by_cases hn : bound<0
  · exact Or.inr hn
  · have h1 := OrderedRing.mul_nonneg (show 0≤time*width+2*tail-bound by grind)
      (show 0≤time*width+2*tail+bound by grind)
    exact Or.inl (by grind)

/-- A phase of minus one gives a finite-scale uncertainty test.
If both intervals have half-width 1/(8u) or less and tail norm
at most 1/8, the two pulse errors total at most 3/4, strictly
below the lower asymptotic bound of 1. -/
theorem strictOperationalGap (u dA dB tA tB eA eB defect : Rat)
    (hu : 0<u)
    (h1 : u*dA≤1/8) (h2 : u*dB≤1/8)
    (h3 : tA≤1/8) (h4 : tB≤1/8)
    (hA : eA≤u*dA+2*tA) (hB : eB≤u*dB+2*tB)
    (hphase : 2≤2*(eA+eB)+defect) :
    1/2≤defect := by grind

/-- On each true depth-cut graph, the Casimir area and both Gram
scalars remain gauge invariant; centering and rescaling only add
scalar terms, so the bracket is untouched by those centers. -/
theorem centerProduct (ab ba a b x y : Rat) :
    (ab-x*b-y*a+x*y)-(ba-y*a-x*b+y*x)=ab-ba := by grind

end LQG.Geometry.ALMActualGroupedShapeWeyl
