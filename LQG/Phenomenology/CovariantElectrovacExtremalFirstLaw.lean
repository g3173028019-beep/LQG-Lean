import Std

/-! Finite exact algebra for the covariant model-II electrovac
nontrivial electromagnetic coupling Y(mu)=mu. -/
namespace LQG.Phenomenology.CovariantElectrovacExtremalFirstLaw
open Std Lean.Grind

theorem mass_ode_source (G Q z r m : Rat) :
    Q*Q*r^3+z*z*Q*Q*r-2*z*z*G*Q*Q*m =
    Q*Q*r^3+z*z*Q*Q*(r-2*G*m) := by grind

theorem lapse_mass_cancellation (r G Q a L : Rat) :
    L*(r^4+a- G*Q*Q*r*r-a)=L*(r^4-G*Q*Q*r*r) := by grind

theorem extremal_f_derivative (r q2 : Rat) (h : r*r=q2) :
    r*r-q2=0 := by grind

theorem extremal_f_second_derivative (r q2 : Rat) (h : r*r=q2) :
    -r*r+3*q2=2*r*r := by grind

theorem smarr_extremal_scaling (F s Fp : Rat) :
    (F-2*s*Fp)+2*s*Fp=F := by grind

theorem mass_shift_positive_source (z Q F : Rat)
    (hz : z>0) (hQ : Q>0) (hF : F>0) :
    z*z*Q*Q*F>0 := by
  exact OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos hz hz) hQ) hQ) hF

theorem extremal_expansion_first :
    ((-1:Rat)+(4:Rat)/3-(1:Rat)/5)/2=(1:Rat)/15 := by decide +kernel

theorem extremal_expansion_second :
    ((1:Rat)/2+(1:Rat)/18-(4:Rat)/7)/2= -(1:Rat)/126 := by decide +kernel

theorem chemical_potential_expansion (s : Rat) :
    (1+s/15-s*s/126)-2*s*(1/15-s/63)=1-s/15+s*s/42 := by grind

end LQG.Phenomenology.CovariantElectrovacExtremalFirstLaw
#print axioms LQG.Phenomenology.CovariantElectrovacExtremalFirstLaw.lapse_mass_cancellation
#print axioms LQG.Phenomenology.CovariantElectrovacExtremalFirstLaw.extremal_expansion_first
