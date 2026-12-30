import LQG.SpinFoam.RepairMixedSidePressureWitnesses
namespace LQG.SpinFoam.RepairMixedSidePressure
set_option maxHeartbeats 20000000
set_option maxRecDepth 20000

theorem packedAll (i:Fin 227):packedCorrespondence i := by
  exact (show ∀j:Fin 227,packedCorrespondence j by decide +kernel) i

/-- Exact old multipliers checked coordinatewise on all 216 genuine
radial order / side polygon / cap branches in real-inequality semantics. -/
theorem checkedAll (i:Fin 216) :
    certified (branchAt i) (witness i) (denominator i) := by
  exact (show ∀j:Fin 216,certified (branchAt j) (witness j) (denominator j) by decide +kernel) i

theorem strict_gain (x:X)(b:Branch)(g:Gains x)(p:Polygon x b):
    gain x-cost x≥2*x 9+surplus x/96 := by
  have hc:=checkedAll (branchIndex b)
  rw [branchRoundTrip] at hc
  exact strict_gain_of_certificate x b g p _ _ hc

#print axioms packedAll
#print axioms checkedAll
#print axioms strict_gain
end LQG.SpinFoam.RepairMixedSidePressure
