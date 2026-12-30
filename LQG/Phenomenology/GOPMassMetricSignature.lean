import Std
/-! Exact determinant and finite rational threshold for the original
Gambini–Olmedo–Pullin expectation-value metric. The mass ensemble
large-mass limit and signature result are analytical. -/
namespace LQG.Phenomenology.GOPMassMetricSignature
open Std Lean.Grind
variable {R : Type} [Field R]

theorem eigen_metric_det (a ai b c : R) (h:a*ai=1) :
    ((b*b-1)*ai)*(c*c*a)-(-c*b)^2 = -c*c := by
  have h₁ : ((b*b-1)*ai)*(c*c*a)-(-c*b)^2 =
      c*c*((b*b-1)*(a*ai)-b*b) := by grind
  rw [h₁,h]
  grind

theorem polymer_fraction_numerator (u : R) :
    (u-1)*(u+1)+1=u*u := by grind

theorem moment_metric_det (a h1 h2 b c : R) :
    (h2-h1)*(c*c*a)-(-c*b)^2 =
      c*c*(a*h2-b*b-a*h1) := by grind

theorem lapse_completion_det (a ai h1 b c : R) (h:a*ai=1) :
    (b*b*ai-h1)*(c*c*a)-(-c*b)^2= -c*c*a*h1 := by
  have hx : (b*b*ai-h1)*(c*c*a)-(-c*b)^2 =
      c*c*(b*b*(a*ai)-a*h1-b*b) := by grind
  rw [hx,h]
  grind

theorem explicit_radius_inside_euclidean_region :
    (10001/10000:Rat)^8-(10001/10000:Rat)^5 < 1/1296 := by decide +kernel

end LQG.Phenomenology.GOPMassMetricSignature
#print axioms LQG.Phenomenology.GOPMassMetricSignature.eigen_metric_det
