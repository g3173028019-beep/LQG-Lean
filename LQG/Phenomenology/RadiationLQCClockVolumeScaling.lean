import Std
/-! Finite algebra for the original radiation-clock LQC soft-site
positive-frequency physical volume scaling. The infinite spectral
transform, strong convergence, wave profile and moment theorem are
analytical, with no finite-grid replacement of the Hamiltonian. -/
namespace LQG.Phenomenology.RadiationLQCClockVolumeScaling
open Std Lean.Grind
variable {R : Type} [Field R]

theorem scaled_flux (s p a u E y w : R)
    (hw : w=s*a) (hy : y*y=s*s*E) :
    s*(p-E*w*u)=s*p-y*y*a*u := by
  rw [hw,hy]
  grind

theorem scaled_step (u q h a y : R) :
    u+h*(q-a*y*y*u)=(1-y*y*h*a)*u+h*q := by grind

theorem scaled_det (h a y : R) :
    (1-y*y*h*a)*1-h*(-a*y*y)=1 := by grind

theorem first_mass_step (h y : R) :
    (1: R)+h*(0-y*y*1*1)=1-h*y*y := by grind

theorem dynamic_boundary_resolvent_factor (z i : R) (hi : i*i = -1) :
    (z+i)*(z-i)=z*z+1 := by grind

theorem resolvent_partial_fraction_numerator (y z : R) :
    (y*y+1)-(y*y-z*z)=1+z*z := by grind

theorem volume_scaling_factor : (4/3:Rat)^3=64/27 := by decide +kernel

end LQG.Phenomenology.RadiationLQCClockVolumeScaling
#print axioms LQG.Phenomenology.RadiationLQCClockVolumeScaling.scaled_step
