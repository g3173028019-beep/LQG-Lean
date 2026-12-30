import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.ModestoDualHawkingBalance

/-!
Finite algebra for the actual self-dual metric, its two normalized
temperatures and mass-balance obstruction.
The exact wave/tortoise duality and conditional evaporation argument
are analytical in the companion note.
-/

section Field
variable {R : Type} [Field R]

/-- Exact radial inversion of Delta after clearing radius denominators. -/
theorem dual_delta_cleared (x a rp rm : R) :
    (a-rp*x)*(a-rm*x)
      = rp*rm*x*x-a*(rp+rm)*x+a*a := by grind

/-- Static ADM coefficient equals S+2q. -/
theorem mass_coefficient (m P : R) :
    2*m+2*m*P*P+4*m*P=2*m*(1+P)*(1+P) := by grind

/-- Product of the ADM charges of the two inversion exteriors,
    denominator-cleared. -/
theorem mass_product_cleared (M Md m md a0 q v : R)
    (h : q*m*md=a0) (hM : M=m*v) (hMd : Md=md*v) :
    q*M*Md=a0*v*v := by grind

/-- Same global Killing surface-gravity comparison between two horizons. -/
theorem equal_surface_gravity_factor (p n a : R) :
    p*p*(n*n*n*n+a*a)-n*n*(p*p*p*p+a*a)
      =(p*p-n*n)*(a*a-p*p*n*n) := by grind

/-- Normalized temperature equality polynomial factors into self-dual
    root and a quadratic pair. -/
theorem normalized_temperature_factor (x u : R) :
    u*x*x*x-x*x+x-u=(x-1)*(u*x*x+(u-1)*x+u) := by grind

theorem normalized_temperature_discriminant (u : R) :
    (1-u)*(1-u)-4*u*u=(1-3*u)*(1+u) := by grind

/-- Product derivative fixes opposite charge changes. -/
theorem opposite_charge_rate (M Md dM dMd : R)
    (h : M*dMd+Md*dM=0) :
    M*dMd=-(Md*dM) := by grind

end Field

/-- Discriminant criterion example in the small-polymer regime. -/
theorem dual_temperature_pair_discriminant :
    (1:Rat)-2*(1/16)-3*(1/16)*(1/16)>0 := by decide +kernel

end LQG.Phenomenology.ModestoDualHawkingBalance
