import Init.Grind
/-! Physical vacuum + polarized metric modes on equal-scale four-dimensional
Kasner refinement: angular parity, time phase and unfiltered energy. -/
namespace LQG.Continuum.ReggeKasnerWaveStability
theorem paired_leading_hinges (s h p q : Rat) :
  s*h*p*q+s*(-h)*q*p=0 := by grind
theorem time_link_phase (a e cs sn : Rat) (hc : cs^2+sn^2=1) :
  (a+e)^2-((a+e*cs)^2+(e*sn)^2)=2*a*e*(1-cs) := by grind
def invariant (A b u p : Rat) : Rat := A*p^2+b*u^2-A*b*u*p
theorem conserved_unfiltered_energy (A b u p : Rat) :
  invariant A b (u+A*(p-b*u)) (p-b*u)=invariant A b u p := by
  unfold invariant
  grind
theorem cfl_square (A b u p : Rat) :
   4*invariant A b u p=A*(2*p-b*u)^2+b*(4-A*b)*u^2 := by
  unfold invariant
  grind
theorem actual_paired_space_mixed :
 (5/7:Rat)-5/7=0 ∧ (7/9:Rat)-7/9=0 := by decide +kernel
#print axioms time_link_phase
#print axioms conserved_unfiltered_energy
#print axioms cfl_square
end LQG.Continuum.ReggeKasnerWaveStability
