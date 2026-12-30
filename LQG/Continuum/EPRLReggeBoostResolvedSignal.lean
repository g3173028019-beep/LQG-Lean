import Init.Grind
namespace LQG.Continuum.EPRLReggeBoostResolvedSignal

def residual (u b v w : Rat) : Rat := u-b+2*v-2*w

theorem affineAnnihilated (a x y : Rat) :
  residual a (a+y) (a+x+(3/4)*y) (a+x+(1/4)*y)=0 := by unfold residual; grind

theorem rawHeights :
  residual 0 0 (2/7) (1/3)=(-2/21:Rat) ∧
  residual 1 0 (2/7) (1/3)=(19/21:Rat) := by decide +kernel

theorem timeHeight (k : Rat) :
  residual 0 0 (-1/64) (1/64+2*k)= -2*(1/32+2*k) := by unfold residual; grind

theorem stereographicPhaseNorm (p q : Rat) :
  ((3/4*p)*(3/4*q)+p*q)*((-3/4*p)*(-3/4*q)+p*q)=
  (25/16)^2*p^2*q^2 := by grind

theorem kernelDeficit (x : Rat) : x*(1-x)=1/4-(x-1/2)^2 := by grind

theorem physicalGramPeak :
  (1+(4/3:Rat)^2)*(3/5)^2=1 ∧ (1:Rat)+(3/5)^2=34/25 := by decide +kernel

end LQG.Continuum.EPRLReggeBoostResolvedSignal
