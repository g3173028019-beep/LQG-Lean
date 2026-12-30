import LQG.Kinematics.AnalyticDiffGaussUnitaries
import LQG.Kinematics.TranslationIndependence
/-! On the intrinsic, full real-analytic-diffeomorphism covariant AL space,
measurable fields decorrelate exactly outside countably many displacements
along *any* specified nonzero Euclidean direction, without cylindrical or
smooth-state assumptions. -/
noncomputable section
namespace LQG.Kinematics.Graph.AnalyticLines.Translation
open PL MeasureTheory MeasureTheory.Measure ProbabilityTheory
open LQG.Kinematics.Cyl
set_option backward.isDefEq.respectTransparency false
def shift (d:Point) (t:ℝ):Diff:=
  ⟨Homeomorph.addLeft (t • d),by
    constructor
    · apply analyticOnNhd_const.add analyticOnNhd_id
    · apply analyticOnNhd_const.add analyticOnNhd_id⟩
theorem shift_unit (d:Point):shift d 0=1:=by
  apply Subtype.ext;apply Homeomorph.ext;intro p
  change (0:ℝ) • d+p=p;simp
def conflicts (d:Point) (j:Fin 3) (S T:Set Flag):Set ℝ:=(fun q:Flag×Flag=>(q.2.x j-q.1.x j)/d j) '' (S×ˢT)
theorem missed {d:Point} {j:Fin 3} (hd:d j≠0) {t:ℝ} {S T:Set Flag} (h:t∉conflicts d j S T):Disjoint ((Flag.move (shift d t)) '' S) T:=by
  apply Set.disjoint_left.mpr;rintro _ ⟨i,hi,rfl⟩ ht;apply h
  refine ⟨(i,i.move (shift d t)),⟨hi,ht⟩,?_⟩
  change (t*d j+i.x j-i.x j)/d j=t;rw [add_sub_cancel_right,mul_div_cancel_right₀ _ hd]
theorem frame_independence (d:Point) (j:Fin 3) (hd:d j≠0) (f g:(Flag→SU2)→ℂ) (mf:Measurable f) (mg:Measurable g):
    ∃B:Set ℝ,B.Countable ∧ ∀t∉B,IndepFun (f ∘ frames (shift d t)) g (Infinite.edgeLaw Flag):=by
  obtain ⟨S,hs,F,hF,eF⟩:=countable_factor mf
  obtain ⟨T,ht,K,hK,eK⟩:=countable_factor mg
  refine ⟨conflicts d j S T,(hs.prod ht).image _,?_⟩;intro t safe
  let A:=Flag.move (shift d t) '' S
  let project (a:A→SU2) (i:S):=a ⟨Flag.move (shift d t) i.val,Set.mem_image_of_mem _ i.property⟩
  have mp:Measurable project:=measurable_pi_iff.mpr (fun _=>measurable_pi_apply _)
  have dis:=iIndepFun.indepFun_set A T (missed hd safe)
    (iIndepFun_infinitePi (P:=fun _:Flag=>H) (X:=fun _ (x:SU2)=>x) (fun _=>measurable_id)) (fun i=>measurable_pi_apply i)
  rw [eF,eK];exact dis.comp (hF.comp mp) hK
theorem observables (d:Point) (j:Fin 3) (hd:d j≠0) (f g:Connection→ℂ) (mf:Measurable f) (mg:Measurable g):
    ∃B:Set ℝ,B.Countable ∧ ∀t∉B,IndepFun (f ∘ pull (shift d t)) g law:=by
  obtain ⟨B,c,h⟩:=frame_independence d j hd (f ∘ observe) (g ∘ observe) (mf.comp observe_meas) (mg.comp observe_meas)
  refine ⟨B,c,?_⟩;intro t safe
  have same:(f ∘ pull (shift d t)) ∘ observe=(f ∘ observe) ∘ frames (shift d t):=rfl
  have joint:IndepFun ((f ∘ pull (shift d t)) ∘ observe) (g ∘ observe) (Infinite.edgeLaw Flag):=same ▸ h t safe
  apply indepFun_iff_measure_inter_preimage_eq_mul.mpr;intro s r ms mr
  have p:MeasurableSet ((f ∘ pull (shift d t)) ⁻¹' s):=(mf.comp (covariant _).measurable) ms
  have q:=mg mr
  rw [←observed.map_eq,Measure.map_apply observe_meas (p.inter q),Measure.map_apply observe_meas p,Measure.map_apply observe_meas q]
  exact joint.measure_inter_preimage_eq_mul s r ms mr
#print axioms missed
#print axioms observables
end LQG.Kinematics.Graph.AnalyticLines.Translation
