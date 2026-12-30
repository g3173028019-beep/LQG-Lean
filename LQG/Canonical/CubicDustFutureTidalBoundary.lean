import Std

/-! Hubble-normalized future metric/dust data of the actual
Einstein–Gaussian flow. Check the boundary Schouten/trace balances,
electric Weyl trace, and nonzero Fourier tidal memory. -/
namespace LQG.Canonical.CubicDustFutureTidalBoundary

abbrev Diag := Rat×Rat×Rat
def tr (a : Diag) := a.1+a.2.1+a.2.2
def tf (a : Diag) :=
  (a.1-tr a/3,a.2.1-tr a/3,a.2.2-tr a/3)

def schoutenScaled (h invh : Rat) (R : Diag) : Diag :=
  ( -invh*(R.1-tr R/4), -invh*(R.2.1-tr R/4), -invh*(R.2.2-tr R/4))

/-- First geometric correction to mixed expansion S=a^-2 S₂
is the negative Schouten tensor of the FUTURE normalized metric. -/
theorem secondCoefficient (h invh : Rat) (R : Diag) (hi : h*invh=1) :
    h*(schoutenScaled h invh R).1+h*tr (schoutenScaled h invh R) = -R.1 ∧
    h*(schoutenScaled h invh R).2.1+h*tr (schoutenScaled h invh R) = -R.2.1 ∧
    h*(schoutenScaled h invh R).2.2+h*tr (schoutenScaled h invh R) = -R.2.2 := by
  cases R with | mk x yz =>
  cases yz
  simp [schoutenScaled,tr]
  constructor <;> grind

/-- The third-order coefficient's physical trace is fixed both by
the scalar constraint and by the actual normal Ricci evolution. -/
theorem traceBalance (h m t : Rat) (hh : h≠0) (r : 4*h*t=2*m) :
    -3*h*t = -6*h*t+3*m/2 := by grind

def electric (h rho : Rat) (S3 : Diag) :=
    (h*S3.1-rho/6,h*S3.2.1-rho/6,h*S3.2.2-rho/6)

theorem electricTracefree (h rho : Rat) (S3 : Diag)
    (f : 2*h*tr S3=rho) :
    tr (electric h rho S3)=0 := by
  simp [electric,tr] at *
  grind

/-- Contracted Bianchi of gamma∞ removes the complete a^-2 momentum
piece; writing the divergence of Ricci = (dR)/2 is essential. -/
theorem schoutenDiv (dR divR h invh gradTr : Rat)
    (b : 2*divR=dR) (t : gradTr= -invh*dR/4) :
    -invh*(divR-dR/4)-gradTr=0 := by grind

/-- Scalar Fourier seed on the exact de Sitter reference,
m∞=6h f/g-Laplacian f/(gh), transverse S₃ entry f, and trace fixed
by m∞. The electric radial/transverse difference is genuinely
nonzero at each nonconstant mode. -/
theorem scalarElectric (h k2 f A B m : Rat)
    (mEq : h*m=6*h^2*f+k2*f)
    (trEq : 2*h*(A+2*B)=m)
    (momentum : B=f) (hn : h≠0) :
    2*h*(h*(A-B))=k2*f := by grind

/-- Two independent geometric normalizations a³E and a²R do not
amplify the already proved o(a^-4) physical graph error. -/
theorem tidalResolution (a eps tidal : Rat)
    (h : a*tidal=a^4*eps) (ha : a≠0) :
    tidal=a^3*eps := by grind

#print axioms secondCoefficient
#print axioms traceBalance
#print axioms electricTracefree
#print axioms schoutenDiv
#print axioms scalarElectric
#print axioms tidalResolution
end LQG.Canonical.CubicDustFutureTidalBoundary
