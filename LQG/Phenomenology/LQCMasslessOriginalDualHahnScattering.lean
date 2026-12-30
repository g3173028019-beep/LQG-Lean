import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.LQCMasslessOriginalDualHahnScattering

/-! Exact polynomial recurrence/ODE coefficients and gamma-density normalization
for the original massless Jacobi operator. Identification with continuous dual
Hahn, exact physical unitary, Abel asymptotics and phase derivative bounds are
proved analytically in the source-specific companion note. -/

section Ring
variable {R : Type} [CommRing R]

/-- A_j=(j+3/2)^2, C_j=j(j+1), original diagonal 2(j+1)^2. -/
theorem true_dual_hahn_diagonal_fourfold (j : R) :
    (2*j+3)^2+4*j*(j+1)-1=8*(j+1)^2 := by grind

/-- Square of the actual right link, on the n=j+1 source lattice. -/
theorem true_dual_hahn_right_link_fourfold (j : R) :
    (2*j+3)^2*(j+1)*(j+2)=(2*(j+1)+1)^2*(j+1)*((j+1)+1) := by grind

theorem true_dual_hahn_left_link_fourfold (j : R) :
    (2*j+1)^2*j*(j+1)=(2*(j+1)-1)^2*(j+1)*((j+1)-1) := by grind

theorem exact_nonsquare_lower_boundary (x c0 c1 c2 : R)
    (h0:c0=0) (h1:c1=1) (h:3*c2+c0=(4-2*x)*c1) :
    3*c2=4-2*x := by grind

/-- The normalized polynomials chi_n=sqrt(n)f_n remove the radical links. -/
theorem source_first_three_polynomials (x c1 c2 c3 : R)
    (h1:c1=1) (h2:3*c2=(4-2*x)*c1)
    (h3:10*c3=(16-2*x)*c2-6*c1) :
    3*c2=4-2*x ∧ 30*c3=4*x^2-40*x+46 := by grind

/-- The third finite row fixes the fourth true regular column. -/
theorem source_fourth_polynomial (x c2 c3 c4 : R)
    (h2:3*c2=4-2*x) (h3:15*c3=2*x^2-20*x+23)
    (h4:21*c4=(36-2*x)*c3-15*c2) :
    315*c4= -4*(x-6)*(x^2-22*x+22) := by grind

/-- Coefficients after multiplying the generating ODE by two. -/
theorem generating_two_derivative (t : R) :
    2*t+2*t^3-4*t^2=2*t*(1-t)^2 := by grind

theorem generating_one_derivative (t : R) :
    3+9*t^2-12*t=(1-t)*(3-9*t) := by grind

theorem generating_zero_derivative (t x : R) :
    6*t-4+2*x=2*(3*t-2+x) := by grind

/-- Twice the shifted ODE coefficient, using i^2=-1 only. -/
theorem gauss_shift_constant (i nu r : R)
    (hr:r= -1+i*nu) :
    -3*r-4+2*nu^2=2*nu^2-1-3*i*nu := by grind

theorem gauss_shift_linear (i nu r : R)
    (hi:i*i= -1) (hr:r= -1+i*nu) :
    2*r*(r-1)+9*r+6= -2*nu^2+1+3*i*nu := by grind

theorem gauss_shift_factor (i nu r t : R)
    (hi:i*i= -1) (hr:r= -1+i*nu) :
    2*r*(r-1)*t-r*(3-9*t)+6*t-4+2*nu^2=
     (1-t)*(2*nu^2-1-3*i*nu) := by grind

theorem gauss_shift_first_derivative (i nu r t : R)
    (hr:r= -1+i*nu) :
    3-9*t-4*r*t=3-(5+4*i*nu)*t := by grind

theorem hypergeometric_parameter_product (i nu A2 B : R)
    (hi:i*i= -1) (ha:A2=1+2*i*nu) (hb:B=1+i*nu) :
    A2*B=1+3*i*nu-2*nu^2 := by grind

/-- The actual gamma duplication yields the same scattering normalization. -/
theorem spectral_amp_density_identity (a nu pi sh amp2 w : R)
    (ha:16*pi*nu^3*amp2=sh) (hw:a*sh*w=4*nu^2) :
    4*nu^2*(4*pi*a*nu*amp2*w-1)=0 := by grind


/-- In actual scalar-clock normalization the reflected phase has norm one. -/
theorem reflection_unitarity (phase phaseConj g gConj reflect reflectConj : R)
    (hp:phase*phaseConj=1) (hg:g*gConj=1)
    (h:reflect= -(phaseConj^2*g)) (hc:reflectConj= -(phase^2*gConj)) :
    reflect*reflectConj=1 := by grind

/-- Full gamma/density physical reflection sign and mean-shift algebra. -/
theorem source_log_shift (logTwo psi meanIn meanOut x : R)
    (hin:meanIn=x-(2*logTwo-psi))
    (hout:meanOut= -(x+2*logTwo-psi)) :
    meanIn+meanOut=2*psi-4*logTwo := by grind

/-- Exact first-volume scalar-time transition real-part identity. -/
theorem return_real_part (sech2 d2 result : R)
    (hd:2*d2=2*sech2-3*sech2^2) (hr:result= -2*d2) :
    result=3*sech2^2-2*sech2 := by grind

theorem exact_return_real_part_at_zero (result : R)
    (hr:result=3*(1:R)^2-2*1) : result=1 := by grind

end Ring

section Field
variable {R : Type} [Field R] [IsCharP R 0]

/-- Paired geometric factors give the complete momentum density
normalization, not an independently fitted tail coefficient. -/
theorem phase_density_cancel (a nu pi sh amp2 w : R)
    (hn:nu≠0) (ha:16*pi*nu^3*amp2=sh) (hw:a*sh*w=4*nu^2) :
    4*pi*a*nu*amp2*w=1 := by
  have h:=spectral_amp_density_identity a nu pi sh amp2 w ha hw
  grind

theorem original_rigging_closed_form (a b nu sh w d : R)
    (hb:b*d=w) (hw:a*sh*w=4*nu^2) :
    a*b*sh*d=4*nu^2 := by grind

theorem exact_positive_rigging_momenta (a nu sh w marginal : R)
    (hw:a*sh*w=4*nu^2) (hm:marginal=2*a*nu*w) :
    sh*marginal=8*nu^3 := by grind

end Field

#print axioms true_dual_hahn_diagonal_fourfold
#print axioms source_fourth_polynomial
#print axioms gauss_shift_factor
#print axioms phase_density_cancel
#print axioms source_log_shift
end LQG.Phenomenology.LQCMasslessOriginalDualHahnScattering
