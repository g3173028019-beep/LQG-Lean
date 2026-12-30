import LQG.Kinematics.KSQSDBCCBianchiInitial

/-! A genuine old-cycle magnetic derivative not fixed by the metric
and gravity energy. The loop around each integer long BCC edge
tests the proper-time derivative of a connection observable. -/
namespace LQG.Kinematics.KS.QSDBCCWilsonCurrent
open Lean.Grind
open LQG.Kinematics.KS.QSDBCCBianchiInitial
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

/-- d_F a(w) in direction delta f_(c+1)=e_mu,
a=(sqrt(det F)/2) F^-T w, c=0,1,2. Angular polarizations in the
laboratory gauge are held fixed during this operator differentiation. -/
def deriv (c mu port : Nat) : Rat :=
  let w:=port/4
  let z:=port%4
  let a:=acol w
  if z==0 then 0 else
    (jcol c mu)*a (z-1)/2-(jcol c (z-1))*a mu

/-- At the chosen old vertex the closed path arrives by one of the
germs 2,3 and leaves by the other. A simultaneous Gauss rotation
cancels exactly, so only this difference is observed. -/
def relative (mu port : Nat) : Rat := deriv 2 mu port-deriv 1 mu port
def ports10 : Array Nat := #[0,1,2,3,4,5,6,7,9,15]

/-- Columns of this control matrix lie in the common null space of
the original energy plus six absolute metric currents, but have
the indicated Cartesian relative old-link angular velocity. -/
def control : Array (Array Rat) := #[
  #[3,1,1],#[(-2),0,(-1)],#[0,(-2),1],#[0,(-2),(-2)],
  #[16/3,0,(-4/3)],#[4/3,0,(-4/3)],#[4/3,0,8/3],
  #[2,(-2),0],#[0,0,0],#[2,2,0]]
def I10 := List.range 10
def M (r a : Nat) := if r<7 then entry r a else relative (r-7) a
theorem independent_true_link_current :
    I10.all (fun r => R3.all (fun k =>
      ((I10.map (fun c => M r ports10[c]!*(control[c]!)[k]!)).sum) ==
        (if r==k+7 then 1 else 0)))=true := by decide +kernel

def wei (i : Nat) : Rat := if i==0 then 3/2 else 1
def cyclic (i a : Nat) := (i+a)%3
def dsum (i : Nat) := wei (cyclic i 1)+wei (cyclic i 2)-wei i
def rate (i : Nat) := (wei (cyclic i 1)+wei (cyclic i 2))/2-(7:Rat)/2
/-- Three nontrivial actual diamonds, physical angle=gamma*h*dsum. -/
theorem three_diamonds :
    (R3.map dsum,R3.map rate)=([1/2,3/2,3/2],[(-5/2),(-9/4),(-9/4)]) :=
  by decide +kernel

section
variable {A : Type} [CommRing A]

/-- The axial coefficient of the quaternion commutator is nonzero
at all sufficiently small nonzero angles (s=sin(a/2), c=cos(a/2)).
The other two vector coordinates are transverse. -/
theorem perpendicular_commutator_vector (s c : A) :
    (s*c*(2*s*c),s*c*((c^2-s^2)-(c^2+s^2)),s^2*(2*s*c)) =
        (2*c^2*s^2,-(2*c*s^3),2*c*s^3) := by
  apply Prod.ext
  · change s*c*(2*s*c)=2*c^2*s^2
    grind
  · apply Prod.ext
    · change s*c*((c^2-s^2)-(c^2+s^2))= -(2*c*s^3)
      grind
    · change s^2*(2*s*c)=2*c*s^3
      grind

/-- Simultaneous infinitesimal left insertion about the plane normal
with angular speed 2k gives w'=-2k c²s² in the normalized lift. -/
theorem adjoint_axial_slope (w k s c : A) :
    8*w*(-k*(2*c^2*s^2))= -16*w*k*c^2*s^2 := by grind

/-- Derivative of the norm of both Lie steps when the two Cartesian
directions have length-rates x',y'. At equality x=y, only their
average contributes; non-orthogonality enters the Wilson first
derivative multiplied by its initial value zero. -/
theorem equal_component_norm (b bp x y : A) (h : 2*bp=b*(x+y)) :
    4*b*bp=2*b^2*(x+y) := by grind

/-- Fundamental trace 1-2 sin^4(a/2); verify the actual jet
algebraically, including its coefficient before a'. -/
theorem diamond_trace_first_jet (s d e : A) :
    1-2*(s+e*d)^4 =
     1-2*s^4-8*e*s^3*d
       -2*e^2*(6*s^2*d^2+4*e*s*d^3+e^2*d^4) := by grind
end
end LQG.Kinematics.KS.QSDBCCWilsonCurrent

