import Std.Tactic

/-! Physical same-slice axial Schwarzschild graviton from real
geometry: gauge-invariant metric invariant, mixed extrinsic curvature,
constraint reduction and canonical ADM normalization. -/
namespace LQG.Kinematics.SchwarzschildAxialGeometry
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Twice the axial radial gauge invariant, with s=1/r. -/
def metric2 (s hr h2p h2 : R) := 2*hr-h2p+2*s*h2
theorem radial_gauge (s hr h2p h2 xi dx : R) :
    metric2 s (hr-dx+2*s*xi) (h2p-2*dx) (h2-2*xi)
       =metric2 s hr h2p h2 := by simp only [metric2]; grind

/-- Twice sqrt(f) times the mixed K_rA coefficient. -/
def extrinsic (s ht hr_t ht_r : R) := hr_t-ht_r+2*s*ht
theorem time_gauge (s ht hrt htr xiT xiTR : R) :
    extrinsic s (ht-xiT) (hrt-xiTR+2*s*xiT) (htr-xiTR)
       =extrinsic s ht hrt htr := by simp only [extrinsic]; grind

/-- After substituting the axial momentum constraint, the difference
of bare ADM one-form and reduced radial one-form is the radial boundary
density (u δh2)' with u=sqrt(f) K_r. -/
theorem reduced_one_form (s u up dhr dh2 dh2p : R) :
    2*u*dhr+(up+2*s*u)*dh2-u*metric2 s dhr dh2p dh2
      =up*dh2+u*dh2p := by simp only [metric2]; grind

/-- Ψ=−2r sqrt(f) K_r/n and Ψdot=2f H_r/r. The minus sign yields
conventional momentum after an exact field-space derivative. -/
theorem canonical_exchange (n r f u psi dhr dvel : R)
    (hq:2*r*u= -n*psi) (hp:2*f*dhr=r*dvel) :
    4*f*u*dhr= -n*psi*dvel := by grind
theorem field_space_exact (psi vel dpsi dvel : R) :
    -psi*dvel=vel*dpsi-(dpsi*vel+psi*dvel) := by grind
/-- The true angular normalization, not the scalar-harmonic factor.
l(l+1)−2=(l−1)(l+2). -/
theorem harmonic_weight (l : R) :
    (l*(l+1))*(l*(l+1)-2)=(l-1)*l*(l+1)*(l+2) := by grind

/-- Inverse mixed/tracefree K from arbitrary compact free master data
obeys the same axial momentum constraint: n K2 = sqrt(f)(r²u)'. -/
theorem reconstructed_constraint (n r root u up psi psip k2 : R)
    (hu:2*r*u= -n*psi) (hup:2*u+2*r*up= -n*psip)
    (hk:2*k2= -root*(psi+r*psip)) :
    2*n*k2=2*root*(2*r*u+r^2*up) := by grind

#print axioms radial_gauge
#print axioms reduced_one_form
#print axioms canonical_exchange
#print axioms reconstructed_constraint
end LQG.Kinematics.SchwarzschildAxialGeometry
