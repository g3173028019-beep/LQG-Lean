import Std.Tactic

/-! Scalar, first-curvature-derivative readout for genuine vacuum
Robinson–Trautman radiation. The two-radius inversion is exact;
the one-radius spectral symbol is the linearized vacuum RT equation.
No quantization of the curvature scalar is assumed here. -/
namespace LQG.Kinematics.RTCurvatureScreen
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Basic complex Weyl invariants in an aligned Newman–Penrose
frame; a repeated outgoing null direction makes p0=p1=0. -/
def ni (p0 p1 p2 p3 p4 : R) := p0*p4-4*p1*p3+3*p2^2
def nj (p0 p1 p2 p3 p4 : R) :=
  p0*p2*p4-p1^2*p4-p0*p3^2+2*p1*p2*p3-p2^3

theorem aligned_invariants (p a b : R) :
    ni 0 0 p a b=3*p^2 ∧ nj 0 0 p a b= -p^3 := by
  dsimp [ni,nj]; grind
theorem speciality_invisible (p a b : R) :
    (ni 0 0 p a b)^3-27*(nj 0 0 p a b)^2=0 := by
  dsimp [ni,nj]; grind

/-- The RT (u,r) block is [−F,−1;−1,0]; these are both diagonal
and offdiagonal products against its inverse [0,−1;−1,F]. -/
theorem inverse_metric (f : R) :
    (-f)*0+(-1)*(-1)=1 ∧ (-f)*(-1)+(-1)*f=0 ∧
    (-1:R)*0+0*(-1)=0 ∧ (-1:R)*(-1)+0*f=1 := by grind

theorem scalar_gradient (r dr inv f : R) (h : r*dr= -6*inv) :
    r^2*(f*dr^2)=36*inv^2*f := by grind

/-- The physically normalized measurement includes +2M/r. -/
def slice (k w r : R) := k-2*r*w
theorem two_radii (k w r s : R) :
    slice k w r - slice k w s = 2*(s-r)*w ∧
    s*slice k w r-r*slice k w s=(s-r)*k := by
  dsimp [slice]; grind

/-- If 12M*dphi=lambda*(2-lambda)*phi, this is the first
curvature-derivative response at one fixed invariant radius. -/
theorem linear_screen (m r lam phi dphi : R)
    (eom : 12*m*dphi=lam*(2-lam)*phi) :
    6*m*((2-lam)*phi-2*r*dphi)=
      (lam-2)*(r*lam-6*m)*phi := by grind

/-- Positive factor certificate: for r>=2M>0 and lambda>=6 the
eigenvalue is at least lambda²/9. No estimates of a mode were fit. -/
theorem symbol_floor (m r lam : R) :
    9*(lam-2)*(r*lam-6*m)-6*m*lam^2 =
      9*(r-2*m)*lam*(lam-2)+6*m*(2*lam-3)*(lam-6) := by grind

/-- The upper estimate is d <= r*lambda²/(6M) on the same range. -/
theorem symbol_ceiling (m r lam : R) :
    r*lam^2-(lam-2)*(r*lam-6*m)=2*r*lam+6*m*(lam-2) := by grind

/-- Radius-blind surface for an individual radiative harmonic lies
strictly inside 2M; the dipole, unlike any radiative l>=2, is null. -/
theorem dipole (r m : R) : ((2:R)-2)*(r*2-6*m)=0 := by grind
theorem quadrupole (r m : R) : ((6:R)-2)*(r*6-6*m)=24*(r-m) := by grind
theorem rate_product (ell : R) :
    (ell*(ell+1))*(ell*(ell+1)-2)=(ell-1)*ell*(ell+1)*(ell+2) := by grind
end LQG.Kinematics.RTCurvatureScreen
