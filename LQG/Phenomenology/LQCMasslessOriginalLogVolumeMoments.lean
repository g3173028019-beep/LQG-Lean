import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.LQCMasslessOriginalLogVolumeMoments

/-! Finite exact physical scattering phase and weight algebra. The
actual source transfer estimates, moment convergence and domain result
are analytical in the companion note. -/

section Ring
variable {R : Type} [CommRing R]

theorem exact_clock_phase_sum (X Y muIn muOut : R)
    (hin:muIn=X-Y) (hout:muOut= -(X+Y)) :
    muIn+muOut= -2*Y := by grind

theorem centered_direction_difference (X Y mx my : R) :
    (X+Y-(mx+my))-(X-Y-(mx-my))=2*(Y-my) := by grind

theorem centered_direction_sum (X Y mx my : R) :
    (X+Y-(mx+my))+(X-Y-(mx-my))=2*(X-mx) := by grind

end Ring

section Field
variable {R : Type} [Field R] [IsCharP R 0]

theorem exact_phase_derivative_normalization
    (u ud phase phaseDer invpha Xg Yg : R)
    (hi:phase*invpha=1)
    (h:Xg=phase*ud+phaseDer*u)
    (hy:Yg=invpha*phaseDer) :
    invpha*Xg=ud+Yg*u := by grind

theorem two_oscillatory_branch_composition
    (phase invphase plus minus amplitude1 amplitude2 : R)
    (hi:phase*invphase=1)
    (h1:plus=phase*amplitude1)
    (h2:minus=invphase*amplitude2) :
    invphase*plus+phase*minus=amplitude1+amplitude2 := by grind

theorem weighted_clock_center_comparison
    (x t scale center diff : R)
    (hc:center=x-scale*t)
    (hd:diff=t-x/scale) (hs:scale≠0) :
    center= -scale*diff := by grind

end Field

section Weight
theorem source_squared_tail_exponent : (-5:Int)+1= -4 := by decide
theorem cell_variation_tail_exponent : (-3:Int)+1= -2 := by decide
theorem strict_positive_weight_compatible (s : Int) (hs:s<1) :
    2*s-3< -1 := by omega
end Weight

#print axioms exact_clock_phase_sum
#print axioms centered_direction_difference
#print axioms weighted_clock_center_comparison
end LQCMasslessOriginalLogVolumeMoments
