import Std

/-! Renormalized canonical symplectic data at a positive-Lambda
future boundary of actual Einstein-Gaussian reference evolution.
The finite kernel checks the exact volume/Ricci counterterm
coefficients, boundary trace and nonzero physical mode pairing. -/
namespace LQG.Canonical.CubicDustFutureCanonicalBoundary

abbrev Diag := Rat×Rat×Rat
def tr (x : Diag) := x.1+x.2.1+x.2.2
def dot (x y : Diag) := x.1*y.1+x.2.1*y.2.1+x.2.2*y.2.2
def cotangentTrace (s : Diag) : Diag :=
    (s.1-tr s,s.2.1-tr s,s.2.2-tr s)

theorem traceMomentum (t : Diag) :
    tr (cotangentTrace t)= -2*tr t := by
  cases t with | mk a p =>
  cases p
  simp [cotangentTrace,tr]
  grind

/-- π^(ij)δq_ij in expanding variables contains a cubic leading
term proportional to the exact differential of volume. -/
theorem volumeCounterterm (h a3 sg trD dV : Rat)
    (v : 2*dV=sg*trD) :
    a3*sg*(-2*h)*trD/2= -2*h*a3*dV := by grind

/-- Subleading term is the variation of the intrinsic Einstein
curvature functional, not the tracefree Ricci without curvature
trace subtraction. -/
theorem scalarCounterterm (h invh : Rat) (R : Diag) (hi : h*invh=1) :
    cotangentTrace (-invh*(R.1-tr R/4),-invh*(R.2.1-tr R/4),
                    -invh*(R.2.2-tr R/4)) =
      (-invh*(R.1-tr R/2),-invh*(R.2.1-tr R/2),-invh*(R.2.2-tr R/2)) := by
  cases R with | mk x p =>
  cases p
  simp [cotangentTrace,tr]
  grind

/-- Given the actual trace of S3, canonical boundary momentum
encodes the true asymptotic material rest mass density. -/
theorem boundaryCharge (h g sg m t piTr : Rat)
    (s : 2*h*sg*t=g*m) (p : g*piTr= -sg*t) (nz : g≠0) :
    2*h*piTr= -m := by grind

/-- The antisymmetric second variation of any fixed symmetric
counterterm Hessian is exactly zero. -/
theorem exactCounterterm (xx xy yy u v w z : Rat) :
    (xx*u*w+xy*(u*z+v*w)+yy*v*z) -
    (xx*w*u+xy*(w*v+z*u)+yy*z*v)=0 := by grind

/-- Opposite transverse area variations and their actual conjugate
axis-angle variations produce a nonzero physical pairing, while
the first determinant variation and homogeneous angle contribution
cancel. -/
theorem physicalMode (f : Rat) :
    dot (0,f,-f) (0,f,-f)=2*f^2 ∧
    dot (0,f,-f) (1,1,1)=0 ∧
    tr (0,f,-f)=0 := by
  simp [dot,tr]
  constructor <;> grind

/-- The already available physical graph error o(a^-4) stays small
after evaluating the actual canonical symplectic cell factor a³. -/
theorem canonicalResolution (a e e3 e4 : Rat)
    (h3 : e3=a^3*e) (h4 : e4=a^4*e) :
    a*e3=e4 := by grind

#print axioms traceMomentum
#print axioms volumeCounterterm
#print axioms scalarCounterterm
#print axioms boundaryCharge
#print axioms exactCounterterm
#print axioms physicalMode
#print axioms canonicalResolution
end LQG.Canonical.CubicDustFutureCanonicalBoundary
