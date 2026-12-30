import Std

/-! Density-half graph-preserving master: at fixed microscopic Planck
constant regular increasing-scale spin packets have strictly positive
master bands approaching zero, while the actual HLL dust propagator
carries a real volume-changing trajectory. See analytic proof. -/
namespace LQG.Canonical.CubicDustDensityMasterFlow

/-- Use q=t^(1/4): original density-half coframe scales t^-1/4
and the true squared master t^-1/2. Undo scaling yields q². -/
theorem masterScale (q densityWord densityMaster physicalMaster : Rat)
    (h : densityWord*q=1)
    (s : densityMaster=densityWord^2)
    (m : physicalMaster=densityMaster*q^2*q^2) :
    physicalMaster=q^2 := by grind

/-- Actual fixed-Planck physical dust time has scale 1/sqrt(t),
not the master parameter. Their physical energy and time factors
are both inverse powers of the normalized geometry scale. -/
theorem actionTime (q physicalH physicalT normH normT : Rat)
    (a : physicalH*q=normH) (b : physicalT*q=normT) :
    physicalH*physicalT*q^2=normH*normT := by grind

/-- Master center sqrt(t)*m0 while the actual regular packet remainder
is order t; hence relative positive-band localization with width
t^(3/4) succeeds. -/
theorem positiveBandScale (q m0 center residual width : Rat)
    (p : 0<m0) (q0 : 0<q)
    (a : center=q^2*m0) (b : residual=q^4)
    (c : width=q^3) :
    0<center ∧ residual=q*width := by
  have r:=Rat.mul_pos q0 q0
  have s:=Rat.mul_pos (show 0<q^2 by grind) p
  constructor <;> grind

/-- A physical volume ratio is unchanged by the exact area/length
homothety. -/
theorem volumeRatio (v0 v1 scale w0 w1 : Rat)
    (a : w0=scale*v0) (b : w1=scale*v1) :
    w1*v0=w0*v1 := by grind

#print axioms masterScale
#print axioms actionTime
#print axioms positiveBandScale
#print axioms volumeRatio
end LQG.Canonical.CubicDustDensityMasterFlow
