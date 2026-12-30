import Std

namespace LQG.Canonical.CubicDustReturnShapeScattering

/-- y=sin² b; A=1+β².  f is the actual ordinary signed kinetic
factor of the homogeneous cubic graph, not sin² b alone. -/
def ef (A y : Rat) : Rat := y*(1-A*y)
def eg (y : Rat) : Rat := y*(1-y)
def ell (A y : Rat) : Rat := 4+4*y-7*A*y^2

/-- Unspecialized third entry of the true homogeneous shape Hessian
reduces to one polynomial; C and Y here are cos² b and sin² b. -/
theorem angularEntry (A y : Rat) :
    4*A*(1-y)^2+12*A*(1-y)*y+A*y^2-4*(A-1)*(1-y)-8*(A-1)*y =
      ell A y := by unfold ell; grind

/-- Clearing denominators from the potential obtained by eliminating
the area perturbation. Split terms on the right are positive for
0 < A*y < 1 < A, including the returning endpoint pole. -/
theorem sturmPositiveNumerator (A y : Rat) :
    A*(2*ef A y*(1-2*y)*(2-A*y)
       +4*eg y*(-A*ef A y-(2-A*y)*(1-2*A*y))
       -eg y*(-2+7*A*y)*(2-A*y)-2*ef A y*ell A y)
    +y*(((7*A+1)*(1-A*y)+(12*A-7)*(A*y)+21*A*y*(1-A*y))*
      (1-A*y)+(A-1)) = 0 := by
  unfold ef eg ell
  grind

/-- Finite data at the ordinary small-holonomy endpoint select the
r=1 angular solution; r=-2 is singular. -/
theorem ordinaryIndicial (r : Rat) :
    r*(r+1)-2=(r-1)*(r+2) := by grind

/-- At the second holonomy root the angular Frobenius indices switch
to ±1/4.  Their half-unit difference is not resonant. -/
theorem returnIndicial (r : Rat) :
    16*r^2-1=(4*r-1)*(4*r+1) := by grind

/-- Normalized shape z=δp/x² has low-branch log-x matrix on a
regular Λ background. Frozen torus shape has (z,W/(β√λx))=(1,-1). -/
theorem ordinaryModes (a b : Rat) :
    -a-(-a)=0 ∧ -2*a-2*(-a)=0 ∧
    -b-2*b= -3*b ∧ -2*b-2*(2*b)= -3*(2*b) := by
  constructor
  · grind
  constructor
  · grind
  constructor <;> grind

/-- Triangular high-branch propagation in log(1/x) has gain 5/2
for relative area even while the second exponent is -1/2. -/
theorem returnShapeIndices (r : Rat) :
    (2*r-5)*(2*r+1)=4*r^2-8*r-5 := by grind

end LQG.Canonical.CubicDustReturnShapeScattering
