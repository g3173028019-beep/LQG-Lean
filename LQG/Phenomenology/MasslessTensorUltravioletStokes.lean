import Std

/-! Exact rational singularity arithmetic for the two original effective
massless-LQC tensor wave prescriptions. The conformal complex inverse,
Jost contour shift, asymptotic Fourier evaluation, and Bessel scattering
are analytic in the accompanying note, not assumed as Lean axioms. -/
namespace LQG.Phenomenology.MasslessTensorUltravioletStokes
open Std Lean.Grind

theorem conformal_branch_exponents :
    (5/3 : Rat)*(3/5)=1 ∧
    (-4/3 : Rat)*(3/5)= -4/5 ∧
    (-10/3 : Rat)*(3/5)= -2 ∧
    (-4/5 : Rat)+6/5=2/5 := by decide +kernel

theorem dressed_inverse_square_coefficient :
    (4 : Rat)*(1/9)*(3/5)^2=4/25 := by decide +kernel

theorem exact_indicial_order :
    (1/4 : Rat)-4/25=(3/10)^2 ∧
    (1/2+3/10 : Rat)*(1/2+3/10-1)+4/25=0 ∧
    (1/2-3/10 : Rat)*(1/2-3/10-1)+4/25=0 := by decide +kernel

theorem hybrid_fourier_and_mode_exponents :
    (4/5-1 : Rat) = -1/5 ∧
    (4/5-1-1 : Rat)= -6/5 ∧
    (2*(-6/5) : Rat)= -12/5 := by decide +kernel

theorem dressed_mass_identity (h : Rat) :
    h*(1-4*h)=h-4*h*h := by grind

end LQG.Phenomenology.MasslessTensorUltravioletStokes
#print axioms LQG.Phenomenology.MasslessTensorUltravioletStokes.exact_indicial_order
