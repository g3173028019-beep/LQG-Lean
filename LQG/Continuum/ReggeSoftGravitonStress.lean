import Init.Grind
/-! Algebra of the original homogeneous-soft cubic coupling. The rational
continuation of all signed-simplex Hessians and limiting Einstein stress
are derived in the companion note. -/
namespace LQG.Continuum.ReggeSoftGravitonStress
open Std Lean.Grind
variable {R : Type} [CommRing R]

/-- First derivative of the gauge-invariant Fierz--Pauli polynomial at
a null transverse-traceless plane wave. Terms with a vanishing norm
or trace contribute only in the next soft order. -/
def fpJet (p dp n dn t dt v dv w dw : R) : R :=
  dp*(n-t^2) + p*(dn-2*t*dt) - 4*v*dv + 2*dt*w+2*t*dw
theorem null_tt_jet (k S u v dn dt dv dw : R) :
    fpJet 0 (-k^2*S) (2*(u^2+v^2)) dn 0 dt 0 dv 0 dw =
    -2*k^2*S*(u^2+v^2) := by unfold fpJet; grind
theorem physical_soft_direction (k htt htx hxx : R) :
    k*htt*k+k*htx*k+k*htx*k+k*hxx*k =
    k^2*(htt+2*htx+hxx) := by grind
theorem opposite_beams (rho : R) : rho+rho=2*rho ∧ rho-rho=0 := by
  constructor <;> grind
/-- With c_k=-V/4 in the raw Einstein Hessian, the half-action and
real-wave averaging, 1/(8πG), then the defining stress factor two. -/
theorem isaacson_normalization :
    (2*(1/4)*(1/2)*(1/2)*(1/8):Rat)=1/64 := by decide +kernel
theorem tt_contraction (u v : R) :
    u*u+v*v+v*v+(-u)*(-u)=2*(u^2+v^2) := by grind
theorem null_pressure_trace (k rho : R) :
    -rho*k^2+rho*k^2=0 := by grind
#print axioms null_tt_jet
#print axioms isaacson_normalization
end LQG.Continuum.ReggeSoftGravitonStress
