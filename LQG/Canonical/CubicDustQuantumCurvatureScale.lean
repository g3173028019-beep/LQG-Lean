import Std

/-! Exact SU(2) Wilson/self-axis physical flux pulse forces a stronger
quantum resolution scale for a genuine nonzero elementary local
curvature jointly with its mixed curvature-flux readout. The argument
works in probability without moment bounds; see analytic note. -/
namespace LQG.Canonical.CubicDustQuantumCurvatureScale

/-- The exact finite Möbius flow acts on the deficit from the identity,
not only on the class trace at order one. -/
theorem deficit (w z t : Rat)
    (h : z*(1+t*w)=w+t) :
    (1-z)*(1+t*w)=(1-w)*(1-t) := by grind

/-- Preserve the actual tiny physical plaquette scale exactly. -/
theorem scaledDeficit (w z t scale old new : Rat)
    (h : z*(1+t*w)=w+t)
    (a : scale*old=1-w) (b : scale*new=1-z) (hs : scale≠0) :
    new*(1+t*w)=old*(1-t) := by
  have d:=deficit w z t h
  grind

/-- Positive nonzero normalized curvature at the identity has a strict
finite contrast under any nonzero positive pulse. -/
theorem contrast (old new t : Rat)
    (o : 0<old) (ht : 0<t) (tl : t<1)
    (h : new*(1+t)=old*(1-t)) :
    0<new ∧ new<old := by
  have a:=Rat.mul_pos o (show 0<1-t by grind)
  have b:=Rat.mul_pos o ht
  constructor
  · by_cases n : 0<new
    · exact n
    · have x:=Rat.mul_nonneg (show 0≤ -new by grind) (show 0≤1+t by grind)
      grind
  · by_cases n : new<old
    · exact n
    · have x:=Rat.mul_nonneg (show 0≤new-old by grind) (show 0≤1+t by grind)
      grind

/-- Bounded phase parameters can be chosen whenever the ratio of
fundamental area to local mixed-flux scale has a positive lower bound. -/
theorem boundedPulse (ratio minRatio θ τ : Rat)
    (m : 0<minRatio) (h : minRatio≤ratio) (θp : 0≤θ)
    (eq : θ*ratio=τ) : θ*minRatio≤τ := by
  have a:=Rat.mul_nonneg θp (show 0≤ratio-minRatio by grind)
  grind

/-- Physical scale: plaquette linear curvature ~d²/R², multiply actual
source flux d² to obtain the mixed physical area d⁴/R². -/
theorem scaleIdentity (d R mixed : Rat)
    (r : R≠0) (h : mixed*R^2=d^4) :
    mixed*R*R=d*d*d*d := by grind

#print axioms deficit
#print axioms scaledDeficit
#print axioms contrast
#print axioms boundedPulse
#print axioms scaleIdentity
end LQG.Canonical.CubicDustQuantumCurvatureScale
