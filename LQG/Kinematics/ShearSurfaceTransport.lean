import LQG.Kinematics.GlobalAnalyticRelabel
import LQG.Kinematics.AnalyticArcNaturality
/-! Compatibility of analytic surface flux and actual ambient shear
along every pair of corresponding nonlinear graph carriers, all contacts
and noncommuting profiles included. Collinear carriers must be treated
with their own affine-chart normalization; they are not asserted by the
covariance statement in this file. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas
open PL Set
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
def pullLevel (η:XGraph) (S:Level):Level where
  F:=S.F ∘ spatial η
  analytic:=fun p hp=>(S.analytic _ (mem_univ _)).comp (spatial_analytic η _ hp)
theorem arc_image (η:XGraph) (c d:AnalyticCurve) (same:move η (.X (XGraph.ofCurve c))=.X (XGraph.ofCurve d)) (s t:ℝ):
    imageEdge η (arc c s t)=arc d s t:=by
  change realize (move η (.X (XGraph.ofCurve c))) s t=arc d s t
  rw [same];simp only [realize,dif_neg (show ¬linear (.X (XGraph.ofCurve d)) from d.nonlinear)];rfl
theorem arc_positions (η:XGraph) (c d:AnalyticCurve) (same:move η (.X (XGraph.ofCurve c))=.X (XGraph.ofCurve d)) (t:ℝ):
    aSite d t=spatial η (aSite c t):=by
  have h:=geometric η (.X (XGraph.ofCurve c)) t;rw [same] at h;exact h
theorem oriented_flux (η:XGraph) (c d:AnalyticCurve) (same:move η (.X (XGraph.ofCurve c))=.X (XGraph.ofCurve d))
    (S:Level) (h:Point→SU2) (a:Edge→SU2) (s t:ℝ):
    GeneralSurface.surface (pullLevel η S) (h ∘ spatial η) (pull η a) (arc c s t)=
      pull η (GeneralSurface.surface S h a) (arc c s t):=by
  have pts:=arc_positions η c d same
  have height_eq:height (pullLevel η S) c=height S d:=by
    funext u;exact congrArg S.F (pts u).symm
  have prof (u:ℝ):(h ∘ spatial η) (aSite c u)=h (aSite d u):=congrArg h (pts u).symm
  have sub:Flux.SameCarrier c d (pull η a) a:=by
    intro x y;change a (imageEdge η (arc c x y))=a (arc d x y);rw [arc_image η c d same]
  change Flux.all (pullLevel η S) (h ∘ spatial η) (pull η a) (arc c s t)= GeneralSurface.surface S h a (imageEdge η (arc c s t))
  rw [arc_image η c d same];exact Flux.carrier_natural height_eq prof sub s t
#print axioms oriented_flux
end LQG.Kinematics.Graph.Curved.Atlas
