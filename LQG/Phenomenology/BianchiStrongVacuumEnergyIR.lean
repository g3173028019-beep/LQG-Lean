import Std
/-! Finite threshold coefficient algebra for actual fastest-axis
vacuum infrared energy in the strong Bianchi I family. Differential
mode and finite-volume state comparison are analytical. -/
namespace LQG.Phenomenology.BianchiStrongVacuumEnergyIR
open Std Lean.Grind

theorem fastest_optical_relation (m u : Rat) (h:2*(1-m)*u=m) :
    2*(1-m)*(u-2)=5*m-4 := by grind

theorem local_energy_exponent (u:Rat) :
    2*(u-1/2)-3=2*(u-2) := by grind

theorem q_threshold_factor (q K:Rat) :
    75*q*q-64*(q*q+K)=11*q*q-64*K := by grind

theorem positive_large_q_example :
    (4/5:Rat)^2 < (3/4:Rat) := by decide +kernel

theorem axial_energy_lower (s D b : Rat) (hs:0<s) (hD:0≤D) (hb:0≤b) :
    s*(D+b)≥s*D := by
  have hsp:0≤s := by grind
  have hp:=OrderedRing.mul_nonneg hsp hb
  grind

end LQG.Phenomenology.BianchiStrongVacuumEnergyIR
#print axioms LQG.Phenomenology.BianchiStrongVacuumEnergyIR.fastest_optical_relation
