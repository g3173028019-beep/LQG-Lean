import Std.Tactic
/-! Surface coefficients of the actual time-symmetric Schwarzschild end,
and the finite adjoint action of its spatial translations on mass dipole.
Quantities carry no claim of a continuous boost representation. -/
namespace LQG.Kinematics.KS.MassDipole
open Lean.Grind
variable {R : Type} [CommRing R]

/-- s=1/r and b is n·center. Isotropic conformal factor
(1+M/(2|x-b|))^4: parameter m=M/2 avoids division in the ring.
Everything dropped is divisible by s³. -/
theorem end_jet (m b s : R) :
    (1+m*s+m*b*s^2)^4 =
    1+4*m*s+(4*m*b+6*m^2)*s^2+
    s^3*(12*m^2*b+4*m^3+
       s*(6*m^2*b^2+12*m^3*b+m^4)+
       s^2*(12*m^3*b^2+4*m^4*b)+
       s^3*(4*m^3*b^3+6*m^4*b^2)+
       s^4*(4*m^4*b^3)+s^5*(m^4*b^4)) := by grind

/-- For q=F delta the boost surface integral uses 2[F-r F_r] n.
Its dipole coefficient at r^-2 shifts with b, while the r^-1
mass term does not. -/
def dipoleSurface (m b : R) := 6*(4*m*b+6*m^2)
theorem surface_delta (m b a : R) :
    dipoleSurface m (b+a)-dipoleSurface m b=24*m*a := by
  dsimp [dipoleSurface]; grind
theorem normalized_charge (m a : R) : 24*m*a=12*((2*m)*a) := by grind

/-- Radial/tangential Ricci eigenvalues of a scalar-flat
Schwarzschild time-symmetric end are (-2v,v,v), v=M/areaRadius^3. -/
theorem ricci_readout (v : R) :
    (-2*v)+v+v=0 ∧ (-2*v)^2+v^2+v^2=6*v^2 := by
  constructor <;> grind

def energyMoment (mass position : R) := mass*position
theorem finite_boost_charge (m a p : R) :
    energyMoment m (p+a)-energyMoment m p=m*a := by
  dsimp [energyMoment]; grind
theorem telescope (m a b x : R) :
    (energyMoment m (x+a+b)-energyMoment m (x+a))+
    (energyMoment m (x+a)-energyMoment m x)=m*(a+b) := by
  dsimp [energyMoment]; grind
end LQG.Kinematics.KS.MassDipole
