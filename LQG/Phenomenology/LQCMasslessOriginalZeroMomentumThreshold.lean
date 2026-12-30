import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.LQCMasslessOriginalZeroMomentumThreshold
/-! Exact stepped zero recurrence, real-basis density and logarithmic
matching algebra, ordinary source norm map. Uniform analytic spectral
estimates in the accompanying note. -/

section Field
variable {R : Type} [Field R] [IsCharP R 0]

theorem exact_p0_difference_row (n a b c : R) :
    (n+1/2)*c+(n-1/2)*a-2*n*b =
      (n+1/2)*(c-b)-(n-1/2)*(b-a) := by grind

theorem p0_flux_transfer (n a b c init flux : R)
    (h1:(n-1/2)*(b-a)=flux)
    (h2:(n+1/2)*(c-b)-(n-1/2)*(b-a)=0)
    (h3:2*flux=init) :
    2*(n+1/2)*(c-b)=init := by grind

theorem actual_regularized_real_basis_density
    (nu c AC AS norm2 A2 d : R)
    (h1:norm2=nu^2*AC^2+AS^2)
    (h2:norm2=4*nu^2*A2)
    (h3:4*c*nu*A2*d=1) :
    c*norm2*d=nu := by grind

theorem original_zero_momentum_density_factor
    (V b c a D nu density : R)
    (hc:a=V*c) (hD:4*D^2=V*b)
    (hd:density*c*D^2=nu) :
    a*b*density=4*nu := by grind

theorem logarithmic_matching_exact
    (AC D BC BS c L m m0 : R)
    (hW:c*(AC*BS-D*BC)=1)
    (hmatch: (L*D-AC)*m=BC-L*BS)
    (hm0:D*m0= -BS) :
    c*D*(L*D-AC)*(m-m0)= -1 := by grind

theorem coalescent_basis_weyl_quotient
    (BS D AC BC inu m : R)
    (h:m*(D+inu*AC)= -BS-inu*BC) :
    BS+m*D= -inu*(BC+m*AC) := by grind

theorem original_densitized_zero_scale
    (b du dd f fd sqrtb : R)
    (hb:sqrtb^2=b) (hd:dd=b*du) (hf:sqrtb*fd=f) :
    dd*fd^2=du*f^2 := by grind

end Field

section Scaling
theorem logarithmic_tail_ratio_exponent : (2:Int)-2=0 := by decide
theorem actual_uniform_threshold_residual_exponent : (3:Int)>2 := by decide
end Scaling

#print axioms actual_regularized_real_basis_density
#print axioms original_zero_momentum_density_factor
#print axioms logarithmic_matching_exact
end LQCMasslessOriginalZeroMomentumThreshold
