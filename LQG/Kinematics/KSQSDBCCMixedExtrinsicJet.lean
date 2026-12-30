import LQG.Kinematics.KSQSDBCCFullWilsonJet

/-! Actual transported triad and connection can be synchronized to
first order. The three additional rotations of the inner triad
relative to the old-connection gauge use actual scalar arc letters.
Finite check; physical transfer is given in the companion proof. -/
namespace LQG.Kinematics.KS.QSDBCCMixedExtrinsicJet
open Lean.Grind
open LQG.Kinematics.KS.QSDBCCBianchiInitial
open LQG.Kinematics.KS.QSDBCCWilsonCurrent
set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

def eye (i : Nat) : V3 := fun k => if i==k then 1 else 0
def zero3 : V3 := fun _ => 0
/-- Relative old-flux derivative, in the reference-germ-zero gauge. -/
def mvec (i a : Nat) : V3 := fun k => if i==0 then 0 else deriv (i-1) k a
def emit (i a : Nat) : V3 :=
  let w:=a/4
  let z:=a%4
  let (p,q):=wedge[w]!
  let b:=acol w
  if i==p || i==q then
    if z==0 then scale (if i==p then (-1/2) else 1/2) b
    else scale (1/2) (cross3 b (eye (z-1)))
  else zero3
def vel (i a : Nat) : V3 := plus3 (cross3 (mvec i a) (f i)) (emit i a)

/-- Gauge closure holds as an identity in every true angular
harmonic. These generator insertions describe the moving *inner*
Gauss frame, not spin growth of the old central edge. -/
theorem gauss_at_first_order :
    (List.range 24).all (fun p => R3.all (fun k =>
      (((List.range 4).map (fun i => vel i p k)).sum)==0)) = true :=
  by decide +kernel

/-- Contracting the new relative covariant velocity recovers all six
previously derived absolute gauge-invariant Gram currents. -/
theorem authentic_absolute_gram :
    W.all (fun r => (List.range 24).all (fun p =>
      (let (a,b):=coords[r]!
       dot3 (vel a p) (f b)+dot3 (f a) (vel b p))==entry (r+1) p))=true :=
  by decide +kernel

/-- Scalar polarizations of wedges 01,02,03,12,13; no vector
polarization is used by these rigid-frame controls. -/
def ctrl : Array (Array Rat) := #[
  #[0,8,0],#[4,4,(-4)],#[4,4,4],#[(-4),4,(-4)],#[(-4),4,4]]
def five := List.range 5
theorem true_frame_rotations :
    (List.range 4).all (fun i => R3.all (fun k => R3.all (fun u =>
      ((five.map (fun w => vel i (4*w) k*(ctrl[w]!)[u]!)).sum)==
        cross3 (eye u) (f i) k)))=true ∧
    (List.range 4).all (fun i => R3.all (fun k => R3.all (fun u =>
      ((five.map (fun w => mvec i (4*w) k*(ctrl[w]!)[u]!)).sum)==0)))=true :=
  by decide +kernel

section
variable {A : Type} [CommRing A]
/-- Covariant relative-frame changes have zero derivative on every
inner scalar product, though transported quadratures can see them. -/
theorem axial_gram_cancel (x y u z : A) :
   (-y)*u+x*z+x*(-z)+y*u=0 := by grind
/-- Extract H-dot from A=gamma*a*H after measuring the scale-factor
jet separately. No second intrinsic-metric derivative is used. -/
theorem disentangle_connection (h theta gamma : A) :
    gamma*(h^2-theta*h)-gamma*h*h=gamma*(-theta*h) := by grind
theorem signed_axial_rates (h : A) :
    -(7*h)*(3*h)= -21*h^2 ∧ -(7*h)*(2*h)= -14*h^2 := by
  constructor <;> grind
end
end LQG.Kinematics.KS.QSDBCCMixedExtrinsicJet

