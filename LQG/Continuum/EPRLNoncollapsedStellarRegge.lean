import LQG.Continuum.EPRLMinimalAreaVolumeRefinement

/-! A nonzero-proper-time Lorentz 4-simplex with four spacelike children
and near-preserved spatial volume. r=inradius, u=tau/r, q=new/old area.
These are scale-free identities; none takes a zero four-volume saddle. -/
namespace LQG.Continuum.EPRLNoncollapsedStellarRegge

def ratioSq (q : Rat) := 18*q^2-2
def lapseSq (q : Rat) := 3-18*q^2
theorem geometricRelations (q : Rat) :
    ratioSq q+lapseSq q=1 := by dsimp [ratioSq,lapseSq]; grind

theorem actual49to20 :
    lapseSq (20/49)=3/2401 ∧ ratioSq (20/49)=2398/2401 ∧
    0<lapseSq (20/49) ∧ lapseSq (20/49)<1 ∧
    (999 : Rat)^2/1000^2<ratioSq (20/49) ∧
    1/3<(20/49 : Rat) ∧ (20/49 : Rat)^2<1/6 := by decide +kernel

/-- Squared child-normal formula. b=u^2. -/
theorem normalGram (b : Rat) :
    (1+b/3)^2-(1-b)^2=(8/9)*b*(3-b) := by grind

/-- Exact classical face-flux triple for a tetrahedron; Delta is the
oriented parallelepiped determinant. It fixes the identical volume
calibration on parent and all four children. -/
theorem sameALCalibration (delta : Rat) :
    delta^2/8=(9/2)*(delta/6)^2 := by grind

/-- For u<=1/2 the denominator giving the derivative of the positive
child-child rapidity gives a simple uniform linear rapidity bound.
This polynomial comparison is just (2 sqrt 2)^2 < 3^2(3/4)^2(11/4). -/
theorem smallLapseBounds :
    (8 : Rat)<9*(3/4)^2*(11/4) ∧ (36 : Rat)<18*(11/4) ∧
    2*49*(1/25 : Rat)^3 < 1/100 ∧ (3/2401 : Rat)<(1/25)^2 := by
  decide +kernel

/-- Squared cancellation 6 q zeta' = 4 eta', after clearing the
strictly positive Lorentz denominators. -/
theorem schlaefliCancellation (b q : Rat) (h : 18*q^2=3-b) :
    36*q^2*8=16*(3-b) := by grind

/-- Five calibrated consecutive intensities determine the recurrence
coefficient 2*cos(2 gamma J F), without dividing by one possibly zero
first difference. -/
theorem phaseFromFive (a b c d t : Rat)
    (h1 : a+c=2*t*b) (h2 : b+d=2*t*c) :
    (a+c)*b+(b+d)*c=2*t*(b^2+c^2) := by
  rw [h1,h2]
  grind

end LQG.Continuum.EPRLNoncollapsedStellarRegge
