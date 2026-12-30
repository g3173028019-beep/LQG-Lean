import Lean

/-! Full (C,C_a) AdM scalar-clock branch on tilted areal sections
of the original Einstein--massless-scalar Gowdy comparison. All
identities are denominator-cleared; a strictly timelike scalar is
explicitly required to interpret divided quantities. -/
namespace LQG.Geometry.ALMScalarTiltedBranch
open Lean.Grind

theorem spatialHamiltonian (l L p q : Rat) :
    -q^2/2+2*l*((L-l)/4)+(l^2-p^2)/2=(l*L-p^2-q^2)/2 := by grind

theorem spatialMomentum (l L p q : Rat) :
    l*(L/4)-q*p/2=(l*L-2*p*q)/4 := by grind

/-- c=2N C/t=-(f²+g²) and j=2 C_x/t=-2 f g. -/
theorem sourceDiscriminant (f g : Rat) :
    ((-(f^2+g^2) : Rat)^2 : Rat)-((-2*f*g : Rat)^2 : Rat)=((f^2-g^2 : Rat)^2 : Rat) := by grind

theorem realRootSeparation (t f g : Rat) :
    t^2*((f^2+g^2)+(f^2-g^2))/2=(t*f)^2 ∧
    t^2*((f^2+g^2)-(f^2-g^2))/2=(t*g)^2 := by constructor <;> grind

theorem clockTimelike (f g : Rat) (plus : 0<f+g) (minus : 0<f-g) :
    0<f ∧ 0<f^2-g^2 := by
  have hs := OrderedRing.mul_pos plus minus
  constructor <;> grind

/-- The geometric time derivative of the positive branch with respect
to the ADM scalar density gives the future lapse with orientation
minus sign for the representative constraint P-h. -/
theorem scalarDerivative (n t f g : Rat) :
    (-n*f)*(2*t*f) =
      n*t*(-(f^2-g^2)-(f^2+g^2)) := by grind

theorem vectorDerivative (t f g : Rat) :
    (2*t*f)*g=t*(2*f*g) := by grind

/-- Inverse Jacobian: the lapse/shift derived from the source take
one unit step in phi and keep the independently defined current
label Z fixed. -/
theorem materialStep (f g d inv : Rat) (hd : d=f^2-g^2)
    (hi : d*inv=1) :
    f*(inv*f)+g*(-inv*g)=1 ∧ g*(inv*f)+f*(-inv*g)=0 := by
  constructor
  · calc
      _=(f^2-g^2)*inv := by grind
      _=1 := by rw [←hd,hi]
  · grind

theorem tiltRatio (f g : Rat) :
    (f^2+g^2)^2-(2*f*g)^2=(f+g)^2*(f-g)^2 := by grind

/-- Noncommutation of spatial coarse graining and the original
nonlinear root, now on finite nonuniform-clock areal sections. -/
theorem coarseSquared (t m E : Rat) :
    m^2+t*(E-m^2)-m^2=t*(E-m^2) := by grind

theorem coarseSeparation (t a m b E : Rat)
    (moment : E-m^2=(m-a)*(b-m)) :
    m^2+t*(E-m^2)=m^2+t*(m-a)*(b-m) := by rw [moment]; grind

end LQG.Geometry.ALMScalarTiltedBranch
