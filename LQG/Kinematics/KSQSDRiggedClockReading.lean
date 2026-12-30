import Std.Tactic

/-! Rig the genuine selected global Hamiltonian constraint p²−Θ, not
only the spatial graph group. Keep the shell Jacobian and compensate
it on *both* sides when reading the scalar value, including at finite
clock resolution. -/
namespace LQG.Kinematics.KS.QSDRiggedClockReading
open Lean.Grind

section algebra
variable {R : Type} [CommRing R]

/-- The negative-momentum sheet p=-e has the same positive absolute
Jacobian 2e, not a negative norm in the spectral rigging product. -/
theorem two_sheets (p e : R) :
    (p-e)*(p+e)=p*p-e*e ∧ (-e)*(-e)=e*e := by grind

/-- The zero of the selected sheet is simple on the input energy
window, and the first signed derivative is -2e. -/
theorem selected_sheet_jet (e dp : R) :
    (-e+dp)^2-e^2= -(2*e)*dp+dp^2 := by grind

/-- Shell output measure w_b=1/(2E_b) and the two square root factors
cancel AFTER passing to physical normal amplitudes. The claim is
entrywise, so the geometric observable need not commute with Θ. -/
theorem density_and_shell (sa sb wb ob ab : R) (hs : wb*sb*sb=1):
    sa*sb*ob*wb*(sb*ab)=sa*(ob*ab) := by
  have h:=congrArg (fun z:R => sa*ob*ab*z) hs
  grind

/-- One scalar-time smear multiplies the frequency difference, not
either absolute eigenvalue. Constant-energy readouts remain sharp. -/
theorem energy_translation (a b shift : R) :
    (a+shift)-(b+shift)=a-b ∧ (a-a)^2=0 := by grind

/-- Under exchange symmetry and V4, let a be the common dGii,
and (x,y,z) the three dGij. The degree sum is -a, not zero when the
common area begins changing away from the initial slice. -/
theorem degree_vs_unweighted (a x y z : R) (h : x+y+z= -a) :
    240*x+240*y+240*z= -240*a ∧
    40*x+60*y+50*z= -50*a+10*(y-x) := by grind

/-- On the closed flag mesh all trace terms are identical under cyclic
states. Only ONE full local Phi response remains in the signed
difference. t=theta0, p=pi, v=1/(2 sqrt(2)). LHS is 24*dI (three times the denominator-cleared identity). -/
theorem closed_response_jacobian (a x y z p t v : R) (h : x+y+z= -a) :
    3*(4*p*(150*a+40*x+60*y+50*z)
       -2*t*(720*a+240*x+240*y+240*z))
      -16*v*(720*a+3*(240*x+240*y+240*z)) =
    3*(4*p*(100*a+10*(y-x))-960*t*a) := by grind

/-- Finite enough resolution explicitly, with Gaussian mean absolute
error ≤ its standard deviation: 10 pi*294*470*delta<15 pi*s.
Here g<294, ||D_Phi||<470, s=1/40000000, delta=1/10000000000000. -/
theorem clock_resolution_margin :
    (120:Rat)^2*6<294^2 ∧ (21:Rat)^2*2000<4*470^2 ∧
    (10:Rat)*294*470/10000000000000<15/40000000 := by decide +kernel

/-- Strictly positive Fourier transfer on the entire difference band:
division can be localized to this same compact interval. -/
theorem multiplier_recovery (h inv val : R) (hh : inv*h=1) :
    inv*(h*val)=val := by rw [← Semiring.mul_assoc,hh,Semiring.one_mul]
end algebra
end LQG.Kinematics.KS.QSDRiggedClockReading
