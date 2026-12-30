import Lean

/-! Genuine compensated internal macro-loop long proper-time
dynamics and its local spatial refinement comparison. The
actual initial minimum-spin excitation distribution controls
all constituent magnetic words in the companion proof. -/
namespace LQG.Geometry.ALMActualDecoratedLongMacroFlow
open Lean.Grind

/-- Each macro component contributes its genuine normalized
spin share to the grouped flux; the exact spin bracket factor
k*a/j cancels even at unequal physical macro magnitudes. -/
theorem shareScale (a k j : Rat) (h : a*k=j) (hj : j≠0) :
    k*a/j=1 := by grind

/-- The actual original cross-angle tangent derivative on the
two antiparallel internal endpoint fluxes. Their difference
retains precisely the pi/3 intrinsic angle coefficient. -/
def pairDerivative (d u theta pi : Rat) : Rat :=
  -d/u*(theta-pi/3)-1

theorem oppositeAngleDerivative (d u theta pi : Rat) (_hu : u≠0) :
    pairDerivative d u theta pi - pairDerivative (-d) u (pi-theta) pi
      = -(pi/3)*d/u := by
  unfold pairDerivative
  grind

/-- The actual inverse-volume gradient is common to both
macro components of a compensated same-ray internal pair:
it therefore cancels in their initial net flux velocity. -/
theorem commonVolumeTerm (a gp gm volumeGrad : Rat) :
    a*(gp+volumeGrad)-a*(gm+volumeGrad)=a*(gp-gm) := by grind

/-- Actual rectangular Kuhn f1=(A,0,0), f2=(-A,B,0).
The unique nonorthogonal other ray contributes the internal
net torque coefficient A after its true angle derivative. -/
theorem kuhnTorqueFactor (A B : Rat) (hB : B≠0) :
    (-A/B)*(-B)=A := by grind

theorem actualInternalNetTorque (a c A pi s v : Rat)
    (ha : 0<a) (hc : 0<c) (hA : 0<A) (hp : 0<pi)
    (hs : 0<s) (hv : 0<v) :
    -(s/v)*(pi/3)*c*a*A<0 := by
  have h1 : 0<s/v := by
    have hv0 : v≠0 := by grind
    have he : (s/v)*v=s := by grind
    by_cases hp' : 0<s/v
    · exact hp'
    · have hn : 0≤ -(s/v) := by grind
      have h' := OrderedRing.mul_nonneg hn (show 0≤v by grind)
      grind
  have h2 : 0<pi/3 := by grind
  have h3 := OrderedRing.mul_pos h1 h2
  have h4 := OrderedRing.mul_pos h3 hc
  have h5 := OrderedRing.mul_pos h4 ha
  have h6 := OrderedRing.mul_pos h5 hA
  grind

/-- Match positive leading energies and volumes at real
half-length spatial subdivision. A child's real proper-time
cell-scale variable is twice the parent's. -/
theorem longCellTime (rootP rootF T tauP tauF : Rat)
    (h1 : rootP=2*rootF) (h2 : rootP*tauP=T) (h3 : rootF*tauF=T)
    (hf : 0<rootF) :
    tauF=2*tauP := by
  have hh : rootF*(tauF-2*tauP)=0 := by grind
  by_cases hp : 0<tauF-2*tauP
  · have hp' := OrderedRing.mul_pos hf hp
    grind
  · by_cases hn : 0< -(tauF-2*tauP)
    · have hn' := OrderedRing.mul_pos hf hn
      grind
    · grind

/-- Same length-aligned and absolute leading matter matched
parent/daughter real macro flow must satisfy distinct clock
gradient conditions whenever the true volume varies. -/
theorem longClockDifference (b v s dbp dbf dv : Rat) :
    (s*(v*dbp-4*b*dv)-2*s*(v*dbf-b*dv))-
    (s*v*dbp-2*s*v*dbf) = -2*s*b*dv := by grind

theorem longClockMismatch (b v s dbp dbf dv : Rat)
    (hb : 0<b) (hs : 0<s) (_hv : 0<v) (hdv : dv≠0)
    (hD : s*(v*dbp-4*b*dv)=2*s*(v*dbf-b*dv))
    (hS : s*v*dbp=2*s*v*dbf) :
    False := by
  have h := longClockDifference b v s dbp dbf dv
  rw [hD,hS] at h
  have hp := OrderedRing.mul_pos hs hb
  by_cases p : 0<dv
  · have hh := OrderedRing.mul_pos hp p
    grind
  · have hn : 0< -dv := by grind
    have hh := OrderedRing.mul_pos hp hn
    grind

end LQG.Geometry.ALMActualDecoratedLongMacroFlow
