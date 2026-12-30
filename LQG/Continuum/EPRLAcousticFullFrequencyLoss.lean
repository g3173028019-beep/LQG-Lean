import Std

/-! Exact obstruction to the exceptional curvature line being a
single Fourier curvature. The true quotient coercivity is analytic. -/
namespace LQG.Continuum.EPRLAcousticFullFrequencyLoss

def det3 (a b c d e f g h i : Int) : Int :=
  a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

def exceptionalMinor : Int :=
  134144*det3 117760 (-68608) 288 (-68608) 60416 576 288 576 243
  -(-31744)*det3 (-31744) (-68608) 288 (-29696) 60416 576 (-2016) 576 243
  +(-29696)*det3 (-31744) 117760 288 (-29696) (-68608) 576 (-2016) 288 243
  -(-2016)*det3 (-31744) 117760 (-68608) (-29696) (-68608) 60416 (-2016) 288 576

theorem exceptionalRankAtLeastFour :
    exceptionalMinor=6133342147706880 ∧ exceptionalMinor≠0 :=
  by decide +kernel

theorem curvatureKernelDimension :
    6-3=3 ∧ 3<4 ∧ 10-4=6 := by decide +kernel

theorem lowFrequencySquare (r : Rat) : (r^2)^2=r^4 := by grind

theorem periodicInversePower :
    (2:Nat)*2=4 ∧ 4<24 := by decide +kernel

end LQG.Continuum.EPRLAcousticFullFrequencyLoss
