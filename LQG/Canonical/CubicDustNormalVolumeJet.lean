import Std

namespace LQG.Canonical.CubicDustNormalVolumeJet

/-- Denominator-cleared exact material-time/normal-time chain rule.
v1=v_n' N and v2=v_n'' N^2+v_n' N' at that instant. -/
theorem normalClockChain (N Nd v₁ v₂ : Rat) :
    N*((v₂*N^2)+v₁*Nd) - (v₁*N)*Nd = v₂*N^3 := by grind

theorem realHelicalAccelerations :
    let gE : Rat := 47/16
    let gj : Rat := 1/4
    let ag := 6-1/8-gE/2
    let ab := ag-gj^2/(2*gE)
    ag=141/32 ∧ ab=6611/1504 ∧ ab-ag= -1/94 ∧
    1/(1-(gj/gE)^2)=2209/2193 := by decide +kernel

/-- Actual finite Euler derivative for a nearest-neighbor density
q_i*(q_(i+1)-q_i)^2/2. The two directions of differentiation have
to be summed AFTER the lattice shift; omitting the neighbor term
gives a false 1/mu contribution in the continuum variation. -/
def loc (c r : Rat) : Rat := c*(r-c)^2/2

def centerGrad (c r : Rat) : Rat := (r-c)^2/2-c*(r-c)
def rightGrad (c r : Rat) : Rat := c*(r-c)

theorem trueLocalVariation (c r vc vr : Rat) :
    vc*(r-c)^2/2+c*(r-c)*(vr-vc) =
      centerGrad c r*vc+rightGrad c r*vr := by
  unfold centerGrad rightGrad
  grind

/-- The leading simple-pole terms cancel before the finite mesh
acceleration has a limit; this is the exact two-sided Taylor numerator. -/
theorem continuumEulerNumerator (c d e h : Rat) :
    centerGrad c (c+h*d+h^2*e)+rightGrad (c-h*d+h^2*e) c =
      h^2*(-d^2/2-2*c*e)+3*h^3*d*e-h^4*e^2/2 := by
  unfold centerGrad rightGrad
  grind

end LQG.Canonical.CubicDustNormalVolumeJet
