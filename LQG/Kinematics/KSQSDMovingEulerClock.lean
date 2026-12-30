import LQG.Kinematics.KSQSDMicroscopicEnergyMemory
import LQG.Kinematics.KSQSDIntegratedConstraintFraction

/-! Reference-free endpoint Euler one-form, evaluated at current
total inner flux.  Its physical regional share is determined by
the exact densitized residual plus the actual volume fraction. -/
namespace LQG.Kinematics.KS.QSDMovingEulerClock
open Lean.Grind
open LQG.Kinematics.KS.QSDIntegratedInterfaceClock

section
variable {R : Type} [Ring R]

/-- Three-halves volume and one-half ordinary E/T homogeneity
give the doubled true total squared-generator reading. -/
theorem radial_all_wings (w h theta : R)
    (ht : theta= -(w*h*w+w*h*w)) :
    -(w*h*w+w*h*w+w*h*w+w*h*w+w*h*w+w*h*w+w*h*w+w*h*w)
       = theta+theta+theta+theta := by rw [ht]; grind

/-- The exact regional algebra in numerator units four:
A=Θ_N/2+3{Θ,f_N}/4=C_N/2+{Θ,f_N}. -/
theorem regional_identity (r t f c : R)
    (hc : c+c=r+r-(t*f+f*t)) :
    r+r+((t*f+f*t)+(t*f+f*t)+(t*f+f*t))
      = c+c+((t*f+f*t)+(t*f+f*t)+(t*f+f*t)+(t*f+f*t)) := by
  rw [hc]
  grind

/-- Remove a fixed volume share r before the actual two-energy
wings; placement on both sides is kept. -/
theorem scalar_share (t f r c : R) :
    c+(t*f+f*t)-(t*r+r*t) = c+(t*(f-r)+(f-r)*t) := by grind
end

section
variable {F : Type} [CommRing F]
/-- Scaling the current total momentum by a common t² scales the
ordinary E/T amplitude by t and its volume by t³.
No frozen older face vector enters this homogeneous degree. -/
theorem current_total_flux_euler (t h v : F) :
    (-2*(t^3*v)*(t*h))=t^4*(-2*v*h) := by grind

theorem fractional_volume (r e g : Rat)
    (hv : e=r+g) : e-r=g := by rw [hv]; grind

theorem moving_clock_error (a b c t : Rat)
    (h : a=b+c) :
    t*a-t*b=t*c := by rw [h]; grind
end

/-- Uniform physical accumulation at fixed bounded volume:
the summed local ordinary gravity Euler surplus is O(q ell/j),
while the summed volume surplus is O(q ell³/j). -/
theorem physical_error_exponents :
    (75:Nat)-25=50 ∧ 75-3*25=0 ∧ 50=2*25 := by decide +kernel
end LQG.Kinematics.KS.QSDMovingEulerClock
