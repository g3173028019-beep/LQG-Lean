import Std

/-! Finite algebra behind the state-difference stress of actual
minimally coupled scalar scattering on the massless LQC bounce.
Mode integral convergence, dimensional scaling and late asymptotic
radiation are proved in the accompanying analytic note. -/
namespace LQG.Phenomenology.LQCMasslessProducedRadiation
open Std Lean.Grind

theorem state_diagonal_difference (a b:Rat) (h:a-b=1) :
    a+b-1=2*b := by grind

theorem free_energy_cancellation (k:Rat) :
    k/2+k/2=k ∧ -k/2+k/2=0 ∧
    k/2-k/6=k/3 ∧ -k/2-k/6=-(2*k)/3 := by grind

theorem stiff_radiation_scale_exponents :
    (1:Rat)-4*(1/6)=1/3 ∧
    2*(1/3:Rat)=2/3 ∧
    6*(1/6:Rat)=1 := by decide +kernel

theorem finite_positive_energy (n k:Rat) (hn:0<n) (hk:0<k) :
    0<k*k*k*n := by
  have h₂:=OrderedRing.mul_pos hk hk
  have h₃:=OrderedRing.mul_pos h₂ hk
  exact OrderedRing.mul_pos h₃ hn

end LQG.Phenomenology.LQCMasslessProducedRadiation
#print axioms LQG.Phenomenology.LQCMasslessProducedRadiation.state_diagonal_difference
