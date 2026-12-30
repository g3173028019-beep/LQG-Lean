import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.HybridMassiveTensorCanonicalEnergyFluctuations

/-! Exact local canonical energy and original occupation-tail arithmetic.
Actual source asymptotics, Fock probability and lattice limits analytic. -/

section Field
variable {R : Type} [Field R] [IsCharP R 0]

theorem direct_hamiltonian_balance
    (q p omega2 omega2d qd pd Hder : R)
    (hq:qd=p) (hp:pd= -omega2*q)
    (h:2*Hder=2*p*pd+omega2d*q^2+2*omega2*q*qd) :
    2*Hder=omega2d*q^2 := by grind

theorem adiabatic_frequency_ratio
    (r ri W Omega WInv OmegaInv : R)
    (hr:r^2=Omega*WInv) (hri:ri^2=W*OmegaInv)
    (hw:W*WInv=1) (ho:Omega*OmegaInv=1) :
    (r-ri)*(r+ri)=(Omega^2-W^2)*WInv*OmegaInv := by grind

theorem oscillator_mixing_variance
    (n factorial2 mean2 : R)
    (h:factorial2=3*n^2+n)
    (hm:mean2=factorial2+n) :
    mean2-n^2=2*n*(n+1) := by grind

theorem exact_probability_identity
    (n s p : R)
    (hs:(1+n)*s^2=1) (hp:p=1-s) :
    (1+n)*(2*p-p^2)=n := by grind

theorem mean_reference_difference
    (omega nL nAd H_L H_ad : R)
    (hL:H_L=omega*(nL+1/2)) (hA:H_ad=omega*(nAd+1/2)) :
    H_L-H_ad=omega*(nL-nAd) := by grind

theorem actual_two_polarization_variance_coefficient
    (pi C D l3 massA : R)
    (hp:pi≠0) (hC:24*C=pi*massA) (hD:pi^2*D=l3) :
    4*C*D=l3*massA/(6*pi) := by grind

theorem spectral_tail_integral_coefficient
    (C D twoPow s tail : R)
    (hs:3*s=C*D) (ht:tail=s*twoPow) :
    3*tail=C*D*twoPow := by grind

end Field

section Weight
-- Use twice the exponent to preserve the half-integer powers exactly.
theorem mean_shell_exponent : (4+2-9:Int)= -3 := by decide
theorem variance_shell_exponent : (4+4-9:Int)= -1 := by decide
theorem variance_integral_exponent : (-1+2:Int)=1 := by decide
theorem single_pair_tail_exponent : (4-9+2:Int)= -3 := by decide
theorem adiabatic_variance_shell_exponent : (4+4-12:Int)= -4 := by decide
end Weight

#print axioms oscillator_mixing_variance
#print axioms actual_two_polarization_variance_coefficient
#print axioms direct_hamiltonian_balance
end LQG.Phenomenology.HybridMassiveTensorCanonicalEnergyFluctuations
