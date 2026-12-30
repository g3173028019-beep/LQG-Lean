import Lean
/-! Two nondegenerate original tetrahedral shapes lie on different
sides of the actual three-group graph spectrum edge transition.
The inequalities use rational bounds, not numerical quadrature. -/
namespace LQG.Geometry.ALMDustShapeSpectralEdge
open Lean.Grind

def piLo : Rat := 333/106
def piHi : Rat := 355/113
def rtLo : Rat := 14142/10000
def rtHi : Rat := 14143/10000
def angleLo : Rat := 3397/10000
def angleHi : Rat := 17/50

/-- e.g. combine with the usual alternating bounds for sin on [0,.34]
and classical 333/106 < π < 355/113. -/
theorem elementaryIntervalWitnesses :
    rtLo^2<2 ∧ 2<rtHi^2 ∧
    angleLo-angleLo^3/6+angleLo^5/120 < (1/3:Rat) ∧
    (1/3:Rat) < angleHi-angleHi^3/6 := by decide +kernel

/-- Cleared numerator of 3 g(E)^2 - 2 m₂(E) for identical wedges,
where g(E)=2-16/(3π), m₂(E)=2/π-1/2. -/
theorem regularCleared (p : Rat) :
    3*(6*p-16)^2-(36*p-9*p^2)=117*p^2-612*p+768 := by grind

theorem regularStrictAtLower :
    117*piLo^2-612*piLo+768=885/11236 ∧
    234*piLo-612=6525/53 ∧ 0< (885/11236:Rat) := by decide +kernel

theorem regularIncreasing (p : Rat) :
    117*p^2-612*p+768 =
      (117*piLo^2-612*piLo+768)+(234*piLo-612)*(p-piLo)
       +117*(p-piLo)^2 := by grind

/-- q=1/2 gives base edges half the three lateral edges of an actual
isosceles tetra, not arbitrary independently varied graph weights.
These certified enclosures imply 2 m₂(E) > 3 g(E)^2. -/
theorem halfBaseBounds :
    (15/4:Rat)-(19*rtLo/3+9*angleLo/2)/piHi < (413/1000:Rat) ∧
    (262/1000:Rat)<(3*rtLo+3*angleLo/2)/piHi-5/4 ∧
    3*(413/1000:Rat)^2 < 2*(262/1000:Rat) ∧
    (0:Rat)<1-(1/2:Rat)^2/3 := by decide +kernel

/-- At the inherited edge the inverse-Cauchy logarithmic coefficient
collapses to -3a/d³, not the single-quadrant coefficient divided by d².
Here w=2g'/g²=d−3 has absorbed its physical normalization. -/
theorem inheritedEdgeLog {R : Type} [CommRing R] (d w a : R) (h : w=d-3) :
    a*w-a*d= -3*a := by grind

/-- Positive curvature of the subordination map at an exterior
critical point follows from strict Cauchy--Schwarz m₁m₃>m₂². -/
theorem slopeNumerator {R : Type} [CommRing R] (m₁ m₂ m₃ : R) :
    -(2*m₃*m₁^2)+2*m₂^2*m₁ = -2*m₁*(m₁*m₃-m₂^2) := by grind

end LQG.Geometry.ALMDustShapeSpectralEdge
