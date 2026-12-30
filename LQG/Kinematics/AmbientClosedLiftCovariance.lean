import LQG.Kinematics.MixedAnalyticLineCircleLaw
import LQG.Kinematics.ActualCircleHomeomorphismLift
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
/-! A global analytic ambient diffeomorphism maps a geometric compact
support to another compact support. Restrict to these actual subspaces,
transfer through the chosen charts, and lift the resulting genuine circle
homeomorphism. This proves joint preservation of the AL law on the line
and compact-carrier sectors and gives the actual movement of both endpoints.
The arbitrary representative of a lift is not a strict action on raw
frames; the measured transports below do not see simultaneous deck changes. -/
noncomputable section
namespace LQG.Kinematics.Graph.AnalyticLines.CircleCrossings.Mixed
open PL Set MeasureTheory MeasureTheory.Measure ProbabilityTheory
open ClosedCircle.ActualLift
set_option backward.isDefEq.respectTransparency false

def flat (z:Circle):Point:=![(z:ℂ).re,(z:ℂ).im,0]
theorem flat_on (z:Circle):flat z∈circle:=by
  constructor
  · have h:=Complex.sq_norm (z:ℂ);rw [z.norm_coe,one_pow,Complex.normSq_apply] at h
    simpa [flat,pow_two] using h.symm
  · rfl
def unflat (p:circle):Circle:=by
  let z:ℂ:=⟨p.val 0,p.val 1⟩
  have eq:‖z‖^2=1:=by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simpa [z,pow_two] using p.property.1
  exact ⟨z,mem_sphere_zero_iff_norm.mpr (by nlinarith [norm_nonneg z])⟩
def flatHome:Circle≃ₜcircle where
  toFun z:=⟨flat z,flat_on z⟩
  invFun:=unflat
  left_inv z:=Subtype.ext (Complex.ext rfl rfl)
  right_inv p:=by apply Subtype.ext;funext i;fin_cases i <;> first | rfl | exact p.property.2.symm
  continuous_toFun:=by apply Continuous.subtype_mk;apply continuous_pi;intro i;fin_cases i <;> dsimp [flat] <;> fun_prop
  continuous_invFun:=by apply Continuous.subtype_mk;change Continuous (fun p:circle=>(⟨p.val 0,p.val 1⟩:ℂ));fun_prop

def paramHome (c:Closed):Torus≃ₜc.val:=
    ((AddCircle.homeomorphCircle (one_ne_zero: (1:ℝ)≠0)).trans flatHome).trans
      (((chart c).val.image circle).trans (Homeomorph.setCongr (chart_image c).symm))
theorem paramHome_at (c:Closed) (s:ℝ):(paramHome c (π₁ s)).val=site c s:=by
  change (chart c).val (flat (AddCircle.homeomorphCircle _ (π₁ s)))=(chart c).val (embedded s)
  congr 1
  rw [AddCircle.homeomorphCircle_apply,show π₁ s=(s:Torus) from rfl,AddCircle.toCircle_apply_mk]
  have eq:2*Real.pi / 1*s=s*(2*Real.pi):=by ring
  rw [eq]
  funext i;fin_cases i <;>
    simp [flat,embedded,ClosedCircle.point,Circle.coe_exp,Complex.exp_mul_I]

def moved (F:Diff) (c:Closed):Closed:=⟨F.val '' c.val,F*chart c,by
  rw [chart_image c];exact image_image ..⟩
theorem moved_one (c:Closed):moved 1 c=c:=Subtype.ext (image_id _)
theorem moved_mul (F G:Diff) (c:Closed):moved F (moved G c)=moved (F*G) c:=Subtype.ext (image_image ..)
theorem moved_injective (F:Diff):Function.Injective (moved F):=by
  apply Function.LeftInverse.injective (g:=moved F⁻¹);intro c;rw [moved_mul,inv_mul_cancel,moved_one]
def transition (F:Diff) (c:Closed):Torus≃ₜTorus:=
  ((paramHome c).trans (F.val.image c.val)).trans (paramHome (moved F c)).symm
def actualLift (F:Diff) (c:Closed):ClosedCircle.Lift:=(actual (transition F c)).choose
theorem angular (F:Diff) (c:Closed) (s:ℝ):π₁ ((actualLift F c).f s)=transition F c (π₁ s):=
  (actual (transition F c)).choose_spec.2.2 s
theorem physical_end (F:Diff) (c:Closed) (s:ℝ):site (moved F c) ((actualLift F c).f s)=F.val (site c s):=by
  rw [←paramHome_at,angular,←paramHome_at]
  change (paramHome (moved F c) ((paramHome (moved F c)).symm _)).val=_
  rw [Homeomorph.apply_symm_apply];rfl

def pullClosed (F:Diff) (w:ClosedSamples) (c:Closed):ClosedCircle.Sample:=
  (actualLift F c).pull (w (moved F c))
theorem pullClosed_law (F:Diff):MeasurePreserving (pullClosed F) closedLaw closedLaw:=by
  let e:Closed↪Closed:=⟨moved F,moved_injective F⟩
  have reindex:=CyclicMesh.reindex e
  exact (change_charts (actualLift F)).comp reindex
def pullJoint (F:Diff) (w:Samples):Samples:=(pull F w.1,pullClosed F w.2)
theorem joint_covariance (F:Diff):MeasurePreserving (pullJoint F) joint joint:=
  (covariant F).prod (pullClosed_law F)
theorem transformed_arc (F:Diff) (w:Samples) (c:Closed) (s t:ℝ):
    closedArc (pullJoint F w) c s t=closedArc w (moved F c) ((actualLift F c).f s) ((actualLift F c).f t):=
  (actualLift F c).pull_transport _ _ _
#print axioms physical_end
#print axioms joint_covariance
#print axioms transformed_arc
end LQG.Kinematics.Graph.AnalyticLines.CircleCrossings.Mixed
