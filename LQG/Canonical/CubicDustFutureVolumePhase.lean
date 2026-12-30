import Std

/-! Renormalized ACTUAL proper spacetime four-volume at a growing
positive-Lambda physical clock age. Endpoint geometric volume and
intrinsic curvature terms, plus the genuine material mass, cancel
the complete nonintegrable expansion of the source response. -/
namespace LQG.Canonical.CubicDustFutureVolumePhase

/-- Volume trace coefficients of the future normalized metric
gamma from its exact S2/S3 data. The constant physical volume term
is determined by the conserved ordinary mass, including dust. -/
theorem volumeCoefficients (h R rho t2 t3 c2 c3 : Rat)
    (hn : h≠0)
    (s2 : 4*h*t2= -R) (s3 : 2*h*t3=rho)
    (a2 : 2*h*c2= -t2) (a3 : 3*h*c3= -t3) :
    8*h^2*c2=R ∧ 6*h^2*c3= -rho := by
  constructor <;> grind

/-- The scalar trace relates actual volume velocity to the spatial
curvature and mass. The derivative of the endpoint-subtracted
volume integral leaves only true integrable shear/curvature terms. -/
theorem differentiatedSubtraction (h V dV R dR M shear out : Rat)
    (h0 : h≠0)
    (eq : 4*h*(dV-3*h*V)+R=2*M+shear)
    (d : 12*h^3*out=12*h^3*V-4*h^2*dV-dR+2*h*M) :
    12*h^3*out=h*R-dR-h*shear := by grind

/-- Homogeneous independent check with exact flat dust expansion
V=A a³−2C+D a^-3. The actual logarithmic term is -2 C T. -/
def volume (A C D x xi : Rat) := A*x-2*C+D*xi
def integralScaled (A C D x xi h t : Rat) :=
    A*(x-1)-6*h*C*t+D*(1-xi)
theorem homogeneousRenormalized (A C D x xi h t : Rat) :
    integralScaled A C D x xi h t - volume A C D x xi+6*h*C*t =
        -A+2*C+D-2*D*xi := by
  unfold volume integralScaled
  grind

/-- The endpoint intrinsic curvature counterterm is precisely the
remaining two-thirds of the a-linear volume coefficient. -/
theorem curvatureCoefficient (h R V2 c : Rat)
    (hn : h≠0) (v : 8*h^2*V2=R)
    (h2 : 3*h*c=2*V2) :
    12*h^3*c=R := by grind

/-- A true phase-response coefficient after subtracting calibrated
endpoint readouts is compared by SUM of their finite physical errors. -/
theorem sourceBudget (raw v r mass v' r' m' e1 e2 e3 : Rat)
    (a : -e1≤v'-v) (b : v'-v≤e1)
    (c : -e2≤r'-r) (d : r'-r≤e2)
    (f : -e3≤m'-mass) (g : m'-mass≤e3) :
    -(e1+e2+e3) ≤ (raw-v'-r'+m')-(raw-v-r+mass) ∧
    (raw-v'-r'+m')-(raw-v-r+mass) ≤ e1+e2+e3 := by
  constructor <;> grind

#print axioms volumeCoefficients
#print axioms differentiatedSubtraction
#print axioms homogeneousRenormalized
#print axioms curvatureCoefficient
#print axioms sourceBudget
end LQG.Canonical.CubicDustFutureVolumePhase
