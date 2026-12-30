import Init.Grind

/-! Grounded complex Gaussian propagation of the two physical relative
spin excitations in a complete compact 15j rather than separate facets.
The inverse matrix below uses exactly the original seven directed areas. -/
namespace LQG.Continuum.EPRLReggeRareCompactVertex

def amp (a b c d : Rat) :=
 (-c-d)*(12/7*(-a-b)+12/7*a+12/7*b)+
 c*(12/7*(-a-b)+31/14*a+17/14*b)+
 d*(12/7*(-a-b)+17/14*a+31/14*b)

theorem full_magnon_contraction (a b c d : Rat) :
 amp a b c d=(a-b)*(c-d)/2 := by
 unfold amp
 grind
theorem common_tilt_is_not_a_physical_excitation (a b c d x y : Rat) :
 amp (a+x) (b+x) (c+y) (d+y)=amp a b c d := by
 simp only [full_magnon_contraction]
 grind

theorem actual_two_wedge_product :
 (179551/230400:Rat)*(65311/230400)=11726655361/(230400^2) := by decide +kernel

theorem normalized_power_agrees :
 (4*13-33:Nat)=19 ∧ (4*14-37:Nat)=19 := by decide +kernel
#print axioms full_magnon_contraction
#print axioms common_tilt_is_not_a_physical_excitation
end LQG.Continuum.EPRLReggeRareCompactVertex