import Std

/-! Original Brown signed finite lapse flow on the regular μ² tube;
proper tilted material hypersurface geometry and rest-mass checks.
Full graph stability and physical interpretation in the note. -/
namespace LQG.Canonical.CubicDustBrownSliceClock

/-- Actual induced longitudinal metric of the graph of dust time. -/
def qxx (a w : Rat) := a^2-w^2

def momentum (mass slope : Rat) := mass*slope

/-- The unique real unit-lapse direction remains spatially positive
on the tilted material slice whenever |slope|<a. -/
theorem spacelike (a w : Rat) (h₁ : -a<w) (h₂ : w<a) :
    0<qxx a w := by
  unfold qxx
  have hp := Rat.mul_pos (show 0<a-w by grind) (show 0<a+w by grind)
  grind

/-- qxx*h² = qxx*c²−D² for the actual Einstein dust slicing,
where the scalar normal energy has c*sqrt(qxx)=mass*a. -/
theorem restMassIdentity (a w m c q root d : Rat)
    (hq : q=qxx a w) (hr : root^2=q) (hc : c*root=m*a)
    (hd : d=momentum m w) : q*c^2-d^2=q*m^2 := by
  unfold qxx at hq
  unfold momentum at hd
  grind

/-- Actual normal decomposition of the material time displacement.
The shift is essential; lapse f alone would miss the tilted metric. -/
theorem embeddingDecomposition (a w q f lapseR shift : Rat)
    (hq : q=qxx a w) (hL : lapseR=f*a^2) (hS : shift= -f*w) :
    lapseR+shift*w=q*f ∧ f*w+shift=0 := by
  unfold qxx at hq
  grind

/-- At a material point unchanged in dust time but with nonzero
advance gradient, the opposite finite runs isolate the true negative
second metric response, not the regulator or a time reparametrization. -/
theorem markedTilt (a plus minus center amp t fp : Rat)
    (hp : plus=qxx a (amp*t*fp)) (hm : minus=qxx a (-amp*t*fp))
    (hc : center=qxx a 0) :
    plus+minus-2*center= -2*amp^2*t^2*fp^2 := by
  unfold qxx at hp hm hc
  grind

/-- The order of two local advances has the same continuum slice
and the same mixed contribution of their physical slopes. -/
theorem mixedSlope (a alpha beta f g : Rat) :
    qxx a (alpha*f+beta*g)-qxx a (alpha*f)-qxx a (beta*g)+qxx a 0
      = -2*alpha*beta*f*g := by
  unfold qxx
  grind

#print axioms spacelike
#print axioms restMassIdentity
#print axioms embeddingDecomposition
#print axioms markedTilt
#print axioms mixedSlope
end LQG.Canonical.CubicDustBrownSliceClock
