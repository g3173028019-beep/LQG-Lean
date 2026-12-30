import Std

namespace LQG.Canonical.CubicDustRadiativeShapeMemory

/-- Intrinsic Ricci in the proper-x frame of a flat two-torus orbit.
b2=(DB)^2, lap=D^2 B, w2=tr[(G^-1 DG/2)^2]. -/
def ricX (lap b2 w2 : Rat) := -2*lap-2*b2-w2
def ricT (lap b2 : Rat) := -lap-2*b2

/-- Periodic integration by parts gives <D²B>=-2<(DB)²>. Under precisely
this identity the longitudinal shear source is minus full 3-curvature. -/
theorem curvatureWard (L B W : Rat) (hp : L = -2*B) :
    -(ricX L B W-ricT L B)=W-2*B ∧
    -(ricX L B W+2*ricT L B)=W-2*B := by
  unfold ricX ricT
  grind

/-- At every proper time the two exact Einstein equations share the full
nonlinear intrinsic source, independent of tensor polarization. -/
theorem volumeShearWard (acc sdot k m lam vol r : Rat)
    (hv : acc=3*k*m/4+3*lam*vol-r) (hs : sdot = -r) :
    acc-sdot=3*k*m/4+3*lam*vol := by grind

/-- Positive endpoint primitive of x h(x)^2 for the true EdS tensor
ODE h''+4h'/x+h=0, expressed on its nonzero-frequency local jet. -/
def fourPrimitive (x h v : Rat) := (x*v+3*h)^2+(x*h)^2

theorem primitiveJet (x h v acc : Rat) (ode : x*acc+4*v = -x*h) :
    2*(x*v+3*h)*(x*acc+4*v)+2*(x*h)*(h+x*v)= -4*x*h^2 := by
  rw [ode]
  grind

theorem zeroStrain (x v : Rat) :
    fourPrimitive x 0 v=x^2*v^2 := by
  unfold fourPrimitive
  grind

/-- EdS background: M0=24a0/(kappa eta0²). If the TT kinetic strain
has norm-square q, flat initial data at the SAME trace expansion lose
kappa*(M0-Meps)/eps²=a0³ q/4. The second-order shape memory is
eta0² a0² q/48. Their ratio is exactly twice the fractional mass loss. -/
theorem massCalibration (a eta k m deficit q : Rat)
    (h0 : k*m*eta^2=24*a) (h1 : 4*k*deficit=a^3*q) (hk : k≠0) :
    m*(eta^2*a^2*q/48)=2*deficit := by
  have h : k*(m*(eta^2*a^2*q/48))=k*(2*deficit) := by
    calc
      _=(k*m*eta^2)*a^2*q/48 := by grind
      _=(24*a)*a^2*q/48 := by rw [h0]
      _=(4*k*deficit)/2 := by rw [h1]; grind
      _=_ := by grind
  grind

end LQG.Canonical.CubicDustRadiativeShapeMemory
