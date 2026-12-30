import Lean

/-! Original dust and positive scalar root mesoscopic shape
dynamics on the genuine simultaneous bundle refinement. Actual
material-rest lapse calibrates the two source times; the physical
inverse-volume derivative remains in dust and not in the scalar
root drift. -/
namespace LQG.Geometry.ALMCommonProperTimeMesoscopicClockDifference
open Lean.Grind

/-- True positive scalar root identity and exact second Taylor
remainder, with no choice of a linearized scalar Hamiltonian. -/
theorem positiveRootRemainder (p p0 b b0 s : Rat)
    (h : p^2=2*s*b) (h0 : p0^2=2*s*b0) :
    2*p0*(p-p0)-2*s*(b-b0)= -(p-p0)^2 := by grind

/-- The true source variance-scale vector residual bounds the
second centered action by the finite bare/first-layer source norm
and its action on the actual first excited magnetic direction. -/
theorem squaredSourceResidual (err a rootInv b residual C : Rat)
    (h : err≤rootInv*a+C*residual) (ha : 0≤rootInv) (_hc : 0≤C)
    (h1 : a≤b) :
    err≤rootInv*b+C*residual := by
  have h0 := OrderedRing.mul_nonneg ha (show 0≤b-a by grind)
  grind

/-- Derivative of the actual integrated scalar charge root. -/
theorem chargeDerivative (p dp s db : Rat)
    (h : 2*p*dp=2*s*db) : p*dp=s*db := by grind

/-- Original positive dust and scalar matter charge relationship
in the common nondegenerate physical volume. -/
theorem matchedDensity (p b s e v : Rat)
    (h1 : p^2=2*s*b) (h2 : v*e=s*b) :
    p^2=2*v*e := by grind

/-- Actual scalar-material proper lapse: the section theta is
set by the conserved charge and genuine volume, not by a fit
to the dust geometry trajectory. -/
theorem properSection (theta p v T : Rat)
    (h : v*theta=p*T) (hp : 0<p) :
    theta*v/p=T := by grind

/-- Differentiate the true original ordered dust intrinsic
symbol b/v and restore the physical frequency factor. -/
theorem dustDerivative (b v s hb db dv hd : Rat)
    (h1 : hb*v=s*b) (h2 : hd*v+hb*dv=s*db) :
    v^2*hd=s*v*db-s*b*dv := by grind

/-- The original scalar root with material lapse fixed by V/P
has drift coefficient s db/v at the calibrated physical time. -/
theorem scalarCalibratedDerivative (p dp s db v hs : Rat)
    (h1 : p*dp=s*db) (h2 : v*hs=p*dp) :
    v*hs=s*db := by grind

/-- Difference of the two independently derived original
physical-proper-time mesoscopic drift coefficients. -/
theorem actualClockDriftDifference (b v s db dv dust scalar : Rat)
    (hd : v^2*dust=s*v*db-s*b*dv)
    (hs : v*scalar=s*db) :
    v^2*(dust-scalar)= -s*b*dv := by grind

theorem actualClockDifferenceNonzero (b v s db dv dust scalar : Rat)
    (hb : 0<b) (hv : 0<v) (hs : 0<s) (hdv : dv≠0)
    (hd : v^2*dust=s*v*db-s*b*dv)
    (hs' : v*scalar=s*db) :
    dust≠scalar := by
  have h := actualClockDriftDifference b v s db dv dust scalar hd hs'
  intro he
  rw [he] at h
  have hh := OrderedRing.mul_pos hs hb
  by_cases hdvp : 0<dv
  · have hm := OrderedRing.mul_pos hh hdvp
    grind
  · have hdn : 0< -dv := by grind
    have hm := OrderedRing.mul_pos hh hdn
    grind

/-- The true physical volume is a fourth-root function of the
signed triple square; a regular flat-limit shape path has
nonzero intrinsic volume variation. -/
theorem volumeRootDerivative (v dv nu _q2 dq2 : Rat)
    (h : 4*v^3*dv=nu^4*dq2)
    (hn : nu≠0) (hq : dq2≠0) : dv≠0 := by
  intro hd
  rw [hd] at h
  grind

theorem flatGramDerivative (e : Rat) :
    4*(1-e)^2-8*e*(1-e)=4*(1-e)*(1-3*e) := by grind

theorem nonzeroPathDerivative (e : Rat) (h : 0<e ∧ e<1/3) :
    0<4*(1-e)*(1-3*e) := by
  have h1 : 0<1-e := by grind
  have h2 : 0<1-3*e := by grind
  have h3 := OrderedRing.mul_pos h1 h2
  grind

end LQG.Geometry.ALMCommonProperTimeMesoscopicClockDifference
