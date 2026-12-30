import LQG.Kinematics.KSDipoleWilsonContrast

/-! Source-trivialized finite T*SU(2) HH bracket:
the Lie-Poisson correction is one extra mesh power,
while the actual loop/flux momentum constraint is calibrated. -/
namespace LQG.Kinematics.KS.GlobalSemiclassicalHH
open Lean.Grind
open LQG.Kinematics.KS.DipoleWilsonContrast
variable {R : Type} [CommRing R]

def scaleV (h : R) (a : Vec R) : Vec R := ⟨h*a.x,h*a.y,h*a.z⟩

/-- Both genuinely non-Abelian and canonical pieces of the
source-trivialized Poisson bracket with physical derivative scales. -/
theorem finite_poisson_scaling (h : R) (A E B F P : Vec R) :
    dot (scaleV (h^2) A) (scaleV h F)-
    dot (scaleV h E) (scaleV (h^2) B)+
      dot (scaleV (h^2) P) (cross (scaleV h E) (scaleV h F)) =
    h^3*(dot A F-dot E B)+h^4*dot P (cross E F) := by
  cases A
  cases E
  cases B
  cases F
  cases P
  simp only [scaleV,dot,cross]
  grind only

/-- The true plaquette curvature matrix multiplied by the edge
source flux, with the tau basis factor 1/2 cleared. -/
theorem momentum_trace (h : R) (F E : Vec R) :
    2*(prod ⟨0,scaleV (h^2) F⟩ ⟨0,scaleV (h^2) E⟩).s =
      -2*h^4*dot F E := by
  cases F
  cases E
  simp only [prod,dot,scaleV]
  grind only

end LQG.Kinematics.KS.GlobalSemiclassicalHH
