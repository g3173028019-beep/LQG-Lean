import Std

namespace LQG.Canonical.CubicDustMassShellFold

/-- Rational circle time r=tan(omega*t/2); coordinates are homogeneous
so every identity below stays division-free at the two turning branches. -/
def den (r : Rat) := 1+r*r
def volNum (vp w r : Rat) := vp-w*r*r
def velNum (vp w om r : Rat) := -(vp+w)*om*r

/-- The exact two-root Einstein dust energy constraint holds on the whole
rationally parameterized orbit, not just at the regular maximum. -/
theorem orbitConstraint (vp w om r : Rat) :
    (velNum vp w om r)^2 =
      om^2*(vp*den r-volNum vp w r)*(volNum vp w r+w*den r) := by
  unfold velNum volNum den
  grind

/-- Quotient-rule numerator of dV/dr, using actual V=(vp-w*r²)/(1+r²).
Proper time has dt/dr=2/(om*den r). -/
theorem firstJet (vp w r : Rat) :
    (-2*w*r)*den r-volNum vp w r*(2*r)= -2*(vp+w)*r := by
  unfold den volNum
  grind

/-- d(Vdot)/dr and the positive-root clock give Vddot= -om² (V-c),
including the positive volume turn without division by its velocity. -/
theorem secondJet (vp w om r : Rat) :
    (-(vp+w)*om*den r-velNum vp w om r*(2*r))*om =
    -om^2*(2*volNum vp w r-(vp-w)*den r) := by
  unfold den volNum velNum
  grind

/-- On a constant-mass tangent, varying signed shear shifts the maximum.
This is the differentiated exact dust constraint at the actual fold:
(2Vp-2c)dVp=(2s/om²)ds. -/
theorem fixedMassPeakJet (om d s ds dv : Rat)
    (hd : d≠0) (ho : om≠0) (ht : om*om*d*dv=s*ds) :
    dv=s*ds/(om^2*d) := by grind

/-- The recorded material shape excursion is signed; multiplying by
Vp keeps the true conserved shear, rather than identifying it as
fluctuations in conserved matter energy. -/
theorem excursionLaw (vp j bdot width : Rat) (h : vp*bdot=j) :
    vp*(bdot*width)=j*width := by
  calc
    _=(vp*bdot)*width := by grind
    _=_ := by rw [h]

end LQG.Canonical.CubicDustMassShellFold
