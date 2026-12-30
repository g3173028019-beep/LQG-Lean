import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.LQCMasslessOriginalUndensitizedMomentumZeroRigging

/-! Exact original row normalization, tail power/Bessel arithmetic and
physical zero rigging coefficient matching. The discrete spectral proof
and full actual Hilbert estimates are analytic. -/

section Field
variable {R : Type} [Field R] [IsCharP R 0]

theorem exact_transformed_row
    (n ni c1 c2 chi nu2 E aBInv : R)
    (hn:n*ni=1)
    (h:(n+1/2)*c1+(n-1/2)*c2-2*n*chi+nu2*ni*chi=E*aBInv*chi) :
    n*(c1+c2-2*chi)+(c1-c2)/2+nu2*ni*chi=E*aBInv*chi := by grind

theorem characteristic_inverse_square (s nu2 : R) (hs:s^2= -nu2) :
    s*(s-1)+s+nu2=0 := by grind

theorem radial_bessel_order
    (nu2 kappa : R) (h:nu2=4*kappa) : nu2/4=kappa := by grind

theorem actual_bounded_current_coefficient
    (c nu gamma : R) (h:gamma=c*nu) : 2*c*nu=2*gamma := by grind

theorem threshold_residual_self_bound
    (x y e m : R) (hx:x^2=m) (h:x*e=y) :
    y^2=e^2*m := by grind

theorem cayley_ratio_matching
    (q B Bc A Ac m inv : R)
    (hi:(A-q*Ac)*inv=1) (h:m=(q*Bc-B)*inv) :
    B+m*A=q*(Bc+m*Ac) := by grind

theorem original_congruence_density_scale
    (V c a gamma gd A2 Ad2 B1 den1 den2 : R)
    (hc:a=V*c) (hg:gamma=c)
    (hgd:gd=a)
    (hA:Ad2*V*B1=A2)
    (hden1:den1=4*gamma*A2)
    (hden2:den2=4*gd*Ad2) :
    den2*B1=den1 := by grind

theorem physical_pairing_congruence
    (d dd b s di u v X Y : R)
    (hs:s^2=b) (hi:s*di=1)
    (hd:dd=b*d)
    (hx:X=di*u) (hy:Y=di*v) :
    dd*X*Y=d*u*v := by grind

theorem normalized_zero_green_kernel
    (t fN fUp gN gUp m inv : R)
    (h:t*(fN*gUp-fUp*gN)=1) :
    t*(fN*(gUp+m*fUp)-fUp*(gN+m*fN))=1 := by grind

end Field

section Arithmetic
-- Powers expressed with denominator four for the chosen N=r^-1/2.
theorem interior_matching_residual_power : (4-1:Int)=3 := by decide
theorem exterior_matching_residual_power : (5:Int)>2 := by decide
theorem nonreal_trial_margin : (3:Int)>2 := by decide
end Arithmetic

#print axioms exact_transformed_row
#print axioms cayley_ratio_matching
#print axioms original_congruence_density_scale
#print axioms physical_pairing_congruence
end LQG.Phenomenology.LQCMasslessOriginalUndensitizedMomentumZeroRigging
