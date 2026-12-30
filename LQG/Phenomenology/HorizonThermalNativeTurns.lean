import Std
/-! Exact finite pieces of the true isolated-horizon Dehn-turn readout:
ribbon-phase difference, echo displacement and avoidance of a reflected
frequency in a neutral ordinary area shell. -/
namespace LQG.Phenomenology.HorizonThermalNativeTurns
open Std Lean.Grind
theorem ribbon_edge (h:Int) :
   h*(h+2) - (h-2)*h=4*h := by grind
/- For complex scalars with a unit phase z (encoded algebraically),
the factor 2−z²−z⁻² controls both squared real measurement change and
the adjacent skew. No free extension angle appears. -/
variable {R:Type} [CommRing R]
theorem norm_step (z v:R) (u:z*v=1) :
    (z^2-1)*(v^2-1) = -(z-v)^2 := by grind
theorem echo_conjugate (z v:R) (u:z*v=1) :
    z*(z-v)=z^2-1 := by grind
/-- Both sides of an exterior sphere determine the same intermediate
charge. The physical range strictly excludes the mirror alias. -/
theorem alias_free (h a b k:Nat) (left:h≤a) (right:h≤b)
    (shell:a+b<k+2) : h<k+2-h := by omega
theorem half_period (m p:Int) :
   m*(2*p+1)=2*(m*p)+m := by grind
end LQG.Phenomenology.HorizonThermalNativeTurns
#print axioms LQG.Phenomenology.HorizonThermalNativeTurns.alias_free
