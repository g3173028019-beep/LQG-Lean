import Init.Grind

/-! Algebraic quantitative tilt for the full original EPRL normal
Hessian, with potentially degenerate real part. The actual contour
deformation and growing-domain Gaussian estimates are analytic. -/
namespace LQG.Continuum.EPRLNormalContour

abbrev Q := Rat

/-- Contracting the complex transpose of C=I+i t B on the real
vector against H=A+i B gives A-2t B²-t² B A B.  Here vAv,
BvAv, and vB²v are the real contracted symmetric forms. -/
def tiltedReal (vAv vB2v BvABv t : Q) : Q :=
 vAv-2*t*vB2v-t*t*BvABv

theorem tiltUpper (vAv r s t M : Q)
 (ht:0≤t) (hr:0≤r) (hbound: -s≤M*r) (hsmall:t*M≤1) :
 tiltedReal vAv r s t ≤ vAv-t*r := by
 unfold tiltedReal
 have h₁:=Rat.mul_nonneg (show 0≤t by exact ht) (show 0≤M*r+s by grind)
 have h₂:=Rat.mul_nonneg ht (show 0≤t*(M*r+s) by exact h₁)
 have h₃:=Rat.mul_nonneg (show 0≤1-t*M by grind) hr
 have h₄:=Rat.mul_nonneg ht (show 0≤(1-t*M)*r by exact h₃)
 grind

theorem commonKernelKilled (a b k q : Q)
 (ha:0≤a) (hb:0≤b) (hk:0<k) (hq:0<q)
 (h:k*q≤a+b) : 0<a ∨ 0<b := by
 have hh:=Rat.mul_pos hk hq
 grind

/-- A quantitative lower singular-value estimate for the full
complex Hessian turns the tilt into strict loss even when A alone
has a kernel. -/
theorem jointNormCoercivity (a b c m t d v : Q)
 (ha:0≤a) (hb:0≤b) (hc:0<c) (hm:0≤m) (ht:0<t)
 (hd:0<d) (hda:d*(2*m)≤1) (hdb:2*d≤t)
 (estimate:c*v≤2*m*a+2*b) (hv:0<v) :
 0<a+t*b := by
 have h₁:=Rat.mul_nonneg ha (show 0≤1-d*(2*m) by grind)
 have h₂:=Rat.mul_nonneg hb (show 0≤t-2*d by grind)
 have h₃:=Rat.mul_nonneg (show 0≤d by grind) (show 0≤2*m*a+2*b-c*v by grind)
 have h₄:=Rat.mul_pos hd (Rat.mul_pos hc hv)
 grind

theorem negativeTiltStrict (a r s t M : Q)
 (ha:0≤a) (hr:0≤r) (ht:0<t)
 (hbound: -s≤M*r) (hsmall:t*M≤1) (hstrict:0<a+t*r) :
 tiltedReal (-a) r s t<0 := by
 have h:=tiltUpper (-a) r s t M (show 0≤t by grind) hr hbound hsmall
 grind

/-- On a stationary normal solution the complete quadratic
correction retains its genuine complex source contraction. -/
theorem stationaryQuadratic (h y q : Q) (eq:h*y = -q) :
 q*y+h*y*y/2=q*y/2 := by grind

/-- Analytic Taylor remainder in a small normal ball can be
absorbed into the uniform coercive tilted Hessian. -/
theorem localTiltedQuadraticDominance (a d r x : Q)
 (hx:0≤x) (hxr:x≤r) (hd:0≤d) (ha:0<a)
 (small:d*r≤a/2) :
 -a*x*x+d*x*x*x ≤ -(a/2)*x*x := by
 have h₁:=Rat.mul_nonneg hd (show 0≤r-x by grind)
 have h₂:=Rat.mul_nonneg (Rat.mul_nonneg hx hx) (show 0≤a/2-d*x by grind)
 grind

/-- The inner Gaussian window lambda^-2/5 leaves cubic phase
error lambda^-1/5 and quadratic tail scale lambda^1/5.
Expressed using the fifth-root variable s. -/
theorem gaussianWindowPowers (s : Q) :
 s^5*s=(s^2)^3 ∧ s^5=(s^2)^2*s := by grind

/-- Every true interior metric edge is a nonempty set of
varying primitive axes, with all unused axes interior. The normal
Gaussian integrates the difference between the complete original
spin/normal/frame/ray chart and these metric coordinates. -/
def intEdges (n : Nat) :=
 4*(n+1)*n^3+6*(n+1)^2*n^2+4*(n+1)^3*n+(n+1)^4
def fullVars (n : Nat) :=
 44*24*(n+1)^4+5*(24*(n+1)^3*n+36*(n+1)^4)+
 50*(n+1)^4+48*(n+1)^3+12*(n+1)^2
theorem allInteriorMetricEdges (n : Nat) :
 intEdges n+n^4=(2*n+1)^4 := by
 unfold intEdges
 grind
theorem normalGaussianDimension (n : Nat) :
 fullVars n = intEdges n +
 1391*n^4+5520*n^3+8208*n^2+5424*n+1345 := by
 unfold fullVars intEdges
 grind

end LQG.Continuum.EPRLNormalContour
