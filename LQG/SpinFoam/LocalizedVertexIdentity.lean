import LQG.SpinFoam.ReggePhysicalBump

/-! Exact reattachment of the physical weighted Haar vertex to the
nonlinear 44-dimensional Lie/CP¹ local stationary-phase integral.
The arbitrary cutoff below is a physical node plateau times ten
independent angular windows; no mass or Hessian equality is assumed. -/
namespace LQG.SpinFoam.GroupHessian.CriticalConfiguration
open Complex Set Finset MeasureTheory AngularTriangle.Projective.Resolved Filter LightlikePort Metric
open scoped Topology ContDiff
noncomputable section
def jointWindow(A:(Fin 4→Triple)→ℝ)(b:Face→ℂ→ℝ)(q:LieDomain):ℂ:=(A q.1:ℂ)*faceWeights b q.2
def weightKernel(S:CriticalConfiguration)(p:Face→ℝ)(m:ℕ)(A:(Fin 4→Triple)→ℝ)(b:Face→ℂ→ℝ)(q:LieDomain):ℂ:=
    jointWindow A b q*S.scaledKernel p m q*(S.measureDensity q:ℂ)
theorem scaled_cont(S:CriticalConfiguration)(p:Face→ℝ)(m:ℕ):Continuous (S.scaledKernel p m):=by
  simp_rw [funext (S.demodulate_all p m)]
  exact (((S.relative_smooth p).continuous).mul continuous_const).pow m
set_option backward.isDefEq.respectTransparency false in
theorem joint_integrable(S:CriticalConfiguration)(p:Face→ℝ)(m:ℕ){A:(Fin 4→Triple)→ℝ}{b:Face→ℂ→ℝ}
    (wc:Continuous (jointWindow A b))(hc:HasCompactSupport (jointWindow A b)):Integrable (S.weightKernel p m A b):=by
  haveI : IsFiniteMeasureOnCompacts (volume:Measure (Face→ℂ)):=Measure.pi.isFiniteMeasureOnCompacts (fun _:Face=>(volume:Measure ℂ))
  haveI : IsFiniteMeasureOnCompacts (volume:Measure Triple):=Measure.prod.instIsFiniteMeasureOnCompacts (volume:Measure ℂ) (volume:Measure (ℂ × ℂ))
  haveI : IsFiniteMeasureOnCompacts (volume:Measure (Fin 4→Triple)):=Measure.pi.isFiniteMeasureOnCompacts (fun _:Fin 4=>(volume:Measure Triple))
  haveI : IsFiniteMeasureOnCompacts (volume:Measure LieDomain):=Measure.prod.instIsFiniteMeasureOnCompacts _ _
  exact ((wc.mul (S.scaled_cont p m)).mul (Complex.continuous_ofReal.comp S.measureDensity_cont)).integrable_of_hasCompactSupport (μ:=(volume:Measure LieDomain)) (hc.mul_right.mul_right)
theorem phase_unit(S:CriticalConfiguration)(p:Face→ℝ):‖labelledVertex p S.D‖=1:=by
  rw [labelledVertex,norm_prod]
  have h(e:Face):‖labelledFace p S.D e‖=1:=by rw [←S.reference_is_labelled];exact S.reference_unit p e
  simp [h]
set_option backward.isDefEq.respectTransparency false in
theorem local_exact(S:CriticalConfiguration)(base:S.D.frame 0=1)(p:Face→ℝ)(m:ℕ)(b:Face→ℂ→ℝ)(bm:∀e,Measurable (b e))
    (A:(Fin 4→Triple)→ℝ)(am:Measurable A)(sup:Function.support A⊆tripleStrip)
    (wc:Continuous (jointWindow A b))(hc:HasCompactSupport (jointWindow A b)):
    (∫G,(S.groupWindow A G:ℂ)*cut4 S.D p m S.reference G b ∂haar4)=
      (labelledVertex p S.D)^m*S.bareLocal p (fun q=>jointWindow A b q*(S.measureDensity q:ℂ)) m:=by
  haveI : SigmaFinite (volume:Measure Triple):=by change SigmaFinite ((volume:Measure ℂ).prod (volume:Measure (ℂ × ℂ)));infer_instance
  haveI : SigmaFinite (volume:Measure (Fin 4→Triple)):=Measure.pi.sigmaFinite (fun _:Fin 4=>(volume:Measure Triple))
  haveI : SigmaFinite (volume:Measure (Face→ℂ)):=Measure.pi.sigmaFinite (fun _:Face=>(volume:Measure ℂ))
  have full:=S.joint_integrable p m wc hc
  have space:∀G,G∉S.groupCell → (S.groupWindow A G:ℂ)*cut4 S.D p m S.reference G b=0:=by intro G h;simp [groupWindow,indicator_of_notMem h]
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero (s:=S.groupCell) space,groupCell,S.joint_pullback base p m b bm (fun G=>(S.groupWindow A G:ℂ)) (Complex.continuous_ofReal.measurable.comp (S.window_meas am))]
  have on:(∫g in tripleStrip,∫z:Face→ℂ,(S.groupWindow A (moveNodes S g):ℂ)*faceWeights b z*S.scaledKernel p m (g,z)*(S.measureDensity (g,z):ℂ))=
          ∫g in tripleStrip,∫z:Face→ℂ,S.weightKernel p m A b (g,z):=by
    apply setIntegral_congr_fun
    · exact (Measurable.of_eval (fun i=>tripleEquiv.measurable.comp (measurable_pi_apply i))) (.univ_pi fun _=>chart_strip_open.measurableSet)
    · intro g hg;dsimp only;rw [S.window_coord A hg];rfl
  rw [on,setIntegral_eq_integral_of_forall_compl_eq_zero (fun g hg=>?_),←integral_prod (μ:=(volume:Measure (Fin 4→Triple))) (ν:=(volume:Measure (Face→ℂ))) _ full]
  · rw [bareLocal,←integral_const_mul];apply integral_congr_ae;apply ae_of_all;intro q
    have nz:labelledVertex p S.D≠0:=norm_ne_zero_iff.mp (by rw [S.phase_unit];norm_num)
    dsimp only;unfold weightKernel;field_simp [nz] <;> ring
  · have A0:A g=0:=Function.notMem_support.mp (fun h=>hg (sup h))
    simp [weightKernel,jointWindow,A0]
#print axioms local_exact
end
end LQG.SpinFoam.GroupHessian.CriticalConfiguration
