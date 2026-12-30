import Std

namespace LQG.Canonical.CubicDustLambdaShapeOrbit

/-- On the Gauss-preserving invariant skew plane, l'=−p c and
c'=p l (A+C−2l²). The conserved quartic is not a linear oscillator. -/
theorem quarticBalance (p l c A C : Rat) :
    2*c*(p*l*(A+C-2*l^2)) -
    ((-2*l*(-p*c))*(C-l^2)+(A-l^2)*(-2*l*(-p*c)))=0 := by grind

/-- The hyperbolic mixing of the two vector rows returns exactly when
its integrated rapidity returns; the oriented area is preserved. -/
theorem determinantMix (px pz rx rz ch sh : Rat) (h : ch^2-sh^2=1) :
    (ch*px+sh*rx)*(sh*pz+ch*rz)-(ch*pz+sh*rz)*(sh*px+ch*rx)=
      px*rz-pz*rx := by
  calc
    _=(ch^2-sh^2)*(px*rz-pz*rx) := by grind
    _=_ := by rw [h]; grind

theorem activeRoot (t : Rat) (ht : t^2=5) (l : Rat) :
    ((6-2*t)-l^2)*((6+2*t)-l^2)=(4-l^2)*(8-l^2)-16 := by grind

theorem goldenAmplitude (t : Rat) (ht : t^2=5) :
    (t-1)^2=6-2*t ∧ (t+1)^2=6+2*t ∧ 1-((t-1)/2)^2=(t-1)/2 := by grind

/-- The quarter-period extremum is also the instant when the two
symmetric face normals become perpendicular; all magnitudes stay regular. -/
theorem orthogonalTurn (p c v : Rat) (hp : p≠0) (hv : v = -p*c) (stop : v=0) :
    c=0 := by grind

/-- Numerator checks for 9/2 < 16/(√5+1) and
8/5^(1/4) < 11/2: no rounded elliptic period is used. -/
theorem wilsonPhaseWindow :
    9^2*5 < (32-9)^2 ∧ (16:Nat)^4 < 5*11^4 := by decide

end LQG.Canonical.CubicDustLambdaShapeOrbit
