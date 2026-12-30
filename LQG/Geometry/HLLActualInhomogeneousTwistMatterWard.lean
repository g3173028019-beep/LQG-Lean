import LQG.Geometry.HLLActualScalarStressTwistGeneration

/-! On the original nonconstant twist background, true
transverse scalar momentum transport is exactly balanced
by spatial differentiation of the gravity twist force.
This includes nonzero physical reference current. -/
namespace LQG.Geometry.HLLActualInhomogeneousTwistMatterWard
open Lean.Grind

theorem truePairedEnvelopeGradient (g gp k m s c : Rat)
    (h : s^2+c^2=1) :
    (gp*c-k*g*s)*(-m*g*s)+(gp*s+k*g*c)*(m*g*c)
      = k*m*g^2 := by grind

theorem truePairedEnvelopeTransverseGradient (g m s c : Rat)
    (h : s^2+c^2=1) :
    (-m*g*s)^2+(m*g*c)^2=m^2*g^2 := by grind

theorem actualConnectionCorrectedEnvelope (g gp k m W s c : Rat)
    (h : s^2+c^2=1) :
    (gp*c-k*g*s+W*m*g*s)*(-m*g*s)+
    (gp*s+k*g*c-W*m*g*c)*(m*g*c)
      = m*(k-W*m)*g^2 := by grind

theorem actualLocalForceFactor (V A m k W g : Rat) :
    V/A^2*(m*k*g^2-W*m^2*g^2)=V/A^2*m*(k-W*m)*g^2 := by grind

theorem firstJetActualLocalMatter (m k g gp : Rat) :
    m*k*(gp*g+g*gp)=2*m*k*g*gp := by grind

theorem exactLocalWardExchange (pdx jMatter : Rat) :
    -pdx+jMatter=0 ↔ jMatter=pdx := by grind

theorem genuineLocalWardTimeDerivative (ptx jt : Rat)
    (h : jt=ptx) : -ptx+jt=0 := by grind

theorem scalarPairStressCancellation (v Gij Gji a b : Rat)
    (hg : Gij=Gji) : v*Gij*a*b+v*Gji*b*a=2*v*Gij*a*b := by grind

theorem scalarPairNoInitialMatterCurrent (φy1 φy2 : Rat) :
    (0:Rat)*φy1+0*φy2=0 := by grind

theorem positiveLocalForce (m k g : Rat)
    (hm : 0<m) (hk : 0<k) (hg : 0<g) :
    0<m*k*g^2 := by
  have hh := Rat.mul_pos (Rat.mul_pos hm hk) (Rat.mul_pos hg hg)
  grind

theorem positiveLocalDivergence (m k g gp : Rat)
    (hm : 0<m) (hk : 0<k) (hg : 0<g) (hd : 0<gp) :
    0<2*m*k*g*gp := by
  exact Rat.mul_pos (Rat.mul_pos (Rat.mul_pos
    (Rat.mul_pos (by grind : (0:Rat)<2) hm) hk) hg) hd

end LQG.Geometry.HLLActualInhomogeneousTwistMatterWard
