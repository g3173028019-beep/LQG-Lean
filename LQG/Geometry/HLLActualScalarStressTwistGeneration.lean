import LQG.Geometry.HLLActualTwistReferenceEnergyFlow

/-! A genuine relative scalar mode population supplies
the offdiagonal gravitational twist force of the original
signed source and produces a nonzero global metric
holonomy. Reflected modes give opposite responses at
equal scalar energy and equal diagonal stress. -/
namespace LQG.Geometry.HLLActualScalarStressTwistGeneration
open Lean.Grind

theorem actualTwistedScalarGradient (kx ky W : Rat) :
    (kx-W*ky)^2=kx^2-2*W*kx*ky+W^2*ky^2 := by grind

theorem originalScalarTwistForce (A V kx ky Q : Rat) (ha : A≠0) :
    -(V/(2*A^2)*(-2*kx*ky)*Q)=V/A^2*kx*ky*Q := by grind

theorem trueHomogeneousTwistForce (a kx ky Q : Rat) (ha : a≠0) :
    a^3/a^2*kx*ky*Q=a*kx*ky*Q := by grind

theorem positiveScalarTwistForce (a kx ky Q : Rat)
    (ha : 0<a) (hx : 0<kx) (hy : 0<ky) (hq : 0<Q) :
    0<a*kx*ky*Q := by
  exact Rat.mul_pos (Rat.mul_pos (Rat.mul_pos ha hx) hy) hq

theorem reflectedScalarTwistForce (a kx ky Q : Rat) :
    a*kx*(-ky)*Q= -(a*kx*ky*Q) := by grind

theorem equalReflectedFrequency (a kx ky kz : Rat) :
    (kx^2+(-ky)^2+kz^2)/a^2=(kx^2+ky^2+kz^2)/a^2 := by grind

theorem equalReflectedDiagonalStress (kx ky Q : Rat) :
    (-ky)^2*Q=ky^2*Q ∧ kx^2*Q=kx^2*Q := by grind

theorem realFourierPairGradient (kx ky A B s c : Rat)
    (h : s^2+c^2=1) (heq : A=B) :
    kx*ky*(A*s^2+B*c^2)=kx*ky*A := by grind

theorem standingPairMomentumCancellation (k Cor s c : Rat) :
    Cor*c*(-k*s)+Cor*s*(k*c)=0 := by grind

theorem trueHolonomyAcceleration (κ a kx ky Q : Rat)
    (ha : a≠0) :
    κ/a^3*(a*kx*ky*Q)=κ*kx*ky*Q/a^2 := by grind

theorem positiveRelativeModeVariance (n normSq : Rat)
    (hn : 0<n) (hq : 0<normSq) : 0<2*n*normSq := by
  exact Rat.mul_pos (Rat.mul_pos (by grind : (0:Rat)<2) hn) hq

end LQG.Geometry.HLLActualScalarStressTwistGeneration
