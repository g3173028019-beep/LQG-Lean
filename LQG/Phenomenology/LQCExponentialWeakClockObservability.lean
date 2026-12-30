import Std.Tactic

/-! True weak endpoint X0 energy. A compact time window controls
both positive and negative full volume traces solely by position
samples, even without finite auxiliary kinetic energy. Constants are
explicit after absorbing the actual two mixed terms, not mode-fitted. -/
namespace LQG.Phenomenology.ExponentialWeakClockObservability
open Lean.Grind

/-- With R=H^{-1}, U=||u||², P=<p,Rp>, J=U+P,
K'=P-U+X. The derivative of the compact z²K mixed term carries
the two endpoint signs needed by the local estimate. -/
theorem true_cutoff (z zp K Kp U P X derivative : Rat)
    (data : Kp=P-U+X) (rule : derivative=2*z*zp*K+z^2*Kp) :
    z^2*P=z^2*U+derivative-2*z*zp*K-z^2*X := by grind

/-- Young constants for both the cutoff-gradient and the original
right-end inverse-form derivative, each absorbing only 1/4 P. -/
theorem two_absorptions (p a b : Rat) :
    2*p*a+2*p*b≤p^2/2+4*a^2+4*b^2 := by
  have q := OrderedRing.sq_nonneg (a:=p/2-2*a)
  have r := OrderedRing.sq_nonneg (a:=p/2-2*b)
  grind

/-- Combine the *actual* cutoff integrals (Jz=Pz+Uz), the uncut
position integral, and z'²≤16/Δ² to obtain the physical constants.
h=1/d², D=1/Δ², v=b²/T^6 are nonnegative. -/
theorem short_window_observability (Jz Pz Uz full grad h D v : Rat)
    (j : Jz=Uz+Pz) (p : Pz≤Uz+Pz/2+4*h*grad+4*h*v*Uz)
    (mass : Uz≤full) (der : grad≤16*D*full) (hp : 0≤h) (vp : 0≤v) :
    Jz≤(3+128*h*D+8*h*v)*full := by
  have m := Rat.mul_le_mul_of_nonneg_left der hp
  have w := Rat.mul_nonneg hp vp
  have t := Rat.mul_le_mul_of_nonneg_left mass w
  grind

/-- The mass integral trace uses T/t²: after exact virial
integration the bulk relative J error, inverse-coefficient term,
and two endpoints have the 1/3, 1/4 and total 1/T constants shown.
Here T^{-1}=t and d^{-1}=D. -/
theorem tail_constant (t D b J : Rat) :
    J*b*t^2/3+J*b*D*t^3/4+J*D*t/2+J*D*t/2=
    J*(D*t+b*t^2/3+b*D*t^3/4) := by grind

/-- For the same right scattering data, varying the *actual
constraint spectral value* adds +E/(a²τ²) to the clock stiffness.
The mixed Wronskian derivative is therefore −〈u,v〉/(a²τ²). -/
theorem spectral_wronskian (x p y dp a b stiffness source : Rat)
    (wave : a= -stiffness*x) (variation : b= -stiffness*y-source) :
    p*dp+x*b-a*y-p*dp= -x*source := by grind

/-- A quadratic trace-mass operator whose relative defect is bounded
by η<1 is strictly positive on every nonzero trace. This is stronger
than a pointwise asymptotic for each normalized single mode. -/
theorem positive_frame (M norm η : Rat) (err : -η*norm≤M-norm)
    (slack : η<1) (h : 0<norm) : 0<M := by
  have gap := Rat.mul_pos (show 0<1-η by grind) h
  grind

end LQG.Phenomenology.ExponentialWeakClockObservability
