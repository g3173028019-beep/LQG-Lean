import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.HybridMassiveTensorFiniteTimeEnergyTransfer

/-! Finite exact canonical coefficients and time-difference arithmetic.
The graph closure and true state fluctuation estimates are analytical. -/

section Field
variable {R : Type} [Field R] [IsCharP R 0]

theorem canonical_mode_energy_derivative
    (u ud udd omega2 omega2d Bd : R)
    (h:udd= -omega2*u)
    (hd:2*Bd=2*ud*udd+omega2d*u^2+2*omega2*u*ud) :
    2*Bd=omega2d*u^2 := by grind

theorem canonical_mode_number_derivative
    (u v ud vd udd vdd omega2 omega2d Ad : R)
    (hu:udd= -omega2*u) (hv:vdd= -omega2*v)
    (h:Ad=udd*vd+ud*vdd+omega2d*u*v+omega2*(ud*v+u*vd)) :
    Ad=omega2d*u*v := by grind

theorem exact_energy_difference
    (A1 A2 B1 B2 C1 C2 n e f : R) :
    (A2*n+B2*e+C2*f)-(A1*n+B1*e+C1*f)
    =(A2-A1)*n+(B2-B1)*e+(C2-C1)*f := by grind

theorem leading_number_cancels
    (k a1 a2 A1 A2 : R)
    (h1:A1=k+a1) (h2:A2=k+a2) :
    A2-A1=a2-a1 := by grind

theorem time_weighted_number_split
    (k g0 rem A B : R)
    (h:A=k*g0+rem) :
    A*B=g0*k*B+rem*B := by grind

theorem zero_mean_time_weight
    (k g0 rem A : R)
    (h:A=k*g0+rem) (hg:g0=0) :
    A=rem := by grind

theorem energy_smear_variance_scale
    (g0 k alpha beta lead : R)
    (h:lead=g0*k*alpha*beta) :
    2*lead^2=2*g0^2*k^2*alpha^2*beta^2 := by grind

end Field

theorem actual_pair_number_growth (r j : Nat) :
    r+2*(j+1)=r+2*j+2 := by omega

theorem actual_transfer_pair_tail_exponent :
    (2-4+1:Int)= -1 := by decide

theorem actual_population_term_transfer_exponent :
    (-2-9:Int)= -11 := by decide

#print axioms canonical_mode_energy_derivative
#print axioms canonical_mode_number_derivative
#print axioms energy_smear_variance_scale
end LQG.Phenomenology.HybridMassiveTensorFiniteTimeEnergyTransfer
