import Std

/-! A genuine coordinate artifact of the original finite clovers:
spatially relabeled comoving FLRW, exact Gauss and volume, acquires
order-μ² normalized vector residue. It disappears in the proved
continuum covariance but is present on the actual finite regulator.
See exact quaternion and finite-time comparison note. -/
namespace LQG.Canonical.CubicDustRelabelVectorResidue

/-- The two opposite x-directed plaquettes keep distinct cosines.
The signed y-orientation average doubles their y-component difference. -/
theorem cloverOffAxis (cb sb cp cm : Rat) :
    (cb*sb*(cp-1)+cb*sb*(cp-1)
      -cb*sb*(cm-1)-cb*sb*(cm-1))/4 =
    cb*sb*(cp-cm)/2 := by grind

/-- At a symmetric midpoint sample, the squared angular difference
is cubic in spacing and contains the actual spatial derivative. -/
theorem cosineLeading (μ L Lp k : Rat) :
    -((k*(μ*L+μ^2*Lp/2))^2-(k*(μ*L-μ^2*Lp/2))^2)/2 =
    -k^2*μ^3*L*Lp := by grind

/-- The two transverse vector cross contributions ADD, not cancel. -/
theorem shiftLeading (μ L Lp k : Rat) :
    2*((k*μ)*(-k^2*μ^3*L*Lp)/4)=
    -k^3*μ^4*L*Lp/2 := by grind

/-- Physical normalized vector density differs by the exact
dimensionless clover factor μ². -/
theorem vectorScale (μ d : Rat) (h : d*μ^2= -μ^4) (p : μ≠0) :
    d= -μ^2 := by grind

/-- Exact Gaussian-Brown clock difference for strictly timelike C>0. -/
theorem clockContrast (c b d gap : Rat)
    (s : b^2=c^2-d^2/4) (h : gap=c-b) :
    gap*(c+b)=d^2/4 := by grind

theorem contrastPositive (c b d gap : Rat)
    (c0 : 0<c) (b0 : 0≤b) (d0 : d≠0)
    (s : b^2=c^2-d^2/4) (h : gap=c-b) :
    0<gap := by
  have p : 0<d^2 := by
    by_cases q : 0<d
    · have z:=Rat.mul_pos q q
      grind
    · have z:=Rat.mul_pos (show 0< -d by grind) (show 0< -d by grind)
      grind
  have r:=clockContrast c b d gap s h
  by_cases q : 0<gap
  · exact q
  · have n:=Rat.mul_nonneg (show 0≤ -gap by grind) (show 0≤c+b by grind)
    grind

#print axioms cloverOffAxis
#print axioms cosineLeading
#print axioms shiftLeading
#print axioms vectorScale
#print axioms clockContrast
#print axioms contrastPositive
end LQG.Canonical.CubicDustRelabelVectorResidue
