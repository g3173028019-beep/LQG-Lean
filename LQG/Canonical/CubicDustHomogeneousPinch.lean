import Std

namespace LQG.Canonical.CubicDustHomogeneousPinch

/-- The two trigonometric coefficient factors on the homogeneous C4-reduced
original graph, times the transverse and the longitudinal coframes. -/
def compE (z u b p : Rat) : Rat := z*b*b/2 + u*b*p
def compL (z u b p c d : Rat) : Rat :=
  z*b*b*(c+d)*(c+d)/16 + u*b*p*c*(c+d)/4

theorem exactContraction (z u b p c d gamma : Rat) :
    compE z u b p - 2*gamma*compL z u b p c d =
    z*b*b*(1/2-gamma*(c+d)*(c+d)/8) + u*b*p*(1-gamma*c*(c+d)/2) := by
  dsimp [compE,compL]
  grind

/-- For continuum a=sqrt(W), r=a*ax, k=adot, j=axdot, set
N=-2ar, D=kr+2a^2j, and t_left=N/D. Their derivatives satisfy
(N' D-N D')/D^2=-1. One power of a clears the canonical equations. -/
theorem remainingTimeJet (a r k j dn dd : Rat)
    (hn : dn= -2*(2*a*r*k+a*a*a*j))
    (hd : dd=3*r*k*k/2+3*a*a*k*j) :
    dn*(k*r+2*a*a*j)-(-2*a*r)*dd =
      -a*(k*r+2*a*a*j)*(k*r+2*a*a*j) := by
  rw [hn,hd]
  grind

/-- Clearing the integration density at u=T^(1/3): write u^3=1+v.
After substitution all coefficients are strictly positive (g=beta^2>0). -/
def numerator (x g : Rat) : Rat :=
  720*g*x^4+264*g*x^3+240*g*x^2+24*g*x-33*g+
  960*x^4+280*x^3+260*x^2+104*x-11

theorem positiveExpansion (v g : Rat) :
    numerator (1+v) g =
    g*(1215+4176*v+5352*v^2+3144*v^3+720*v^4)
    +1593+5304*v+6860*v^2+4120*v^3+960*v^4 := by
  dsimp [numerator]
  grind

/-- Explicit primitive for the first mesh-delay coefficient, at beta=1. -/
def primitiveOne (t : Rat) : Rat :=
  (1680*t^12-272*t^9-100*t^6-16*t^3+4)/(324*t^11)

theorem intervalEight :
    primitiveOne 2-primitiveOne 1=(113369/18432 : Rat) := by decide +kernel

end LQG.Canonical.CubicDustHomogeneousPinch
