import Std

namespace LQG.Canonical.CubicDustMixedStaticCosmology

/-- Antisymmetric perturbation c₁=c+u,c₂=c−u at c₃ fixed.
Each of the three physical positive factors decreases to second order
even in the chamber with TWO negative angular kernels. -/
theorem shearFactors (c t u R : Rat) :
    (1-(c+u)^2)*(1-(c-u)^2) =
      (1-c^2)^2-2*(1+c^2)*u^2+u^4 ∧
    (t-u/2)*(t+u/2)-R=t^2-R-u^2/4 ∧
    (R-c*(t-u/2))*(R-c*(t+u/2))=(R-c*t)^2-c^2*u^2/4 := by
  constructor
  · grind
  constructor <;> grind

/-- At β²=1/7, c₁=c₂=0, c₃²=3/4, s₃=−1/2.
All three actual gravitational edge coefficients coincide. -/
theorem exactCouplings :
    ((8/7 : Rat)*(3/16)-1/7 = 1/14) ∧
    ((-1/2 : Rat)*(-1/7) = 1/14) := by decide +kernel

structure Mode where
  x : Rat
  y : Rat
  u : Rat
  v : Rat

/-- True axial linearization after reparametrizing the two angular
fluctuations by sqrt(3) and extracting the clock factor sqrt(λ/14). -/
def kick (a : Mode) : Mode :=
  ⟨-3*a.x+3*a.y-18*a.u-9*a.v,9*a.x-9*a.y-9*a.v,
    a.x+6*a.u-3*a.v,a.y-12*a.u+6*a.v⟩

def shape (a : Mode) : Rat := a.x-a.y

theorem measuredCharacteristic (a : Mode) :
    shape (kick (kick (kick (kick a)))) =
    117*shape (kick (kick a))+3240*shape a := by
  simp only [kick,shape]
  grind

/-- The first four proper-time derivatives of the MATERIAL length
ratio determine the whole true axial perturbation. -/
theorem stateFromShape (a : Mode) :
    let f := shape a
    let g := shape (kick a)
    let h := shape (kick (kick a))
    let k := shape (kick (kick (kick a)))
    (1296*f-432*g-9*h+3*k=648*a.x) ∧
    (648*f-432*g-9*h+3*k=648*a.y) ∧
    (-432*f-36*g=648*a.u) ∧
    (-432*f-72*g+9*h+k=648*a.v) := by
  simp only [kick,shape]
  constructor
  · grind
  constructor
  · grind
  constructor <;> grind

end LQG.Canonical.CubicDustMixedStaticCosmology
