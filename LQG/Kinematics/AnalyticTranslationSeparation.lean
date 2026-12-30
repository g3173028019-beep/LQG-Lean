import LQG.Kinematics.ShearStabilizerBridge
import LQG.Kinematics.TranslationIndependence
/-! On the full mixed analytic AL space, a genuine spatial translation
statistically separates any two measurable observables except at a
countable set of displacements, even when their graphs are not finite.
The test uses physical heights of the nonredundant carrier flags. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.DiffVacuum
open PL MeasureTheory MeasureTheory.Measure ProbabilityTheory
open LQG.Kinematics.Cyl
open Symmetry (G)
set_option backward.isDefEq.respectTransparency false
abbrev shift (t:ℝ):G:=Symmetry.fiber (Symmetry.vertical t)
def height (i:Inc):ℝ:=point i.1 i.2 2
theorem height_move (t:ℝ) (i:Inc):height (Symmetry.incident (shift t) i)=height i+t:=by
  unfold height;change point (Symmetry.dest (shift t) i.1) (Symmetry.param (shift t) i.1 i.2) 2=_
  rw [Symmetry.actual,Symmetry.translate_z];rfl
def conflicts (S T:Set Inc):Set ℝ:=(fun q:Inc×Inc=>height q.2-height q.1) '' (S×ˢT)
theorem missed {t:ℝ} {S T:Set Inc} (h:t∉conflicts S T):Disjoint ((Symmetry.incident (shift t)) '' S) T:=by
  apply Set.disjoint_left.mpr;rintro _ ⟨i,hi,rfl⟩ ht;apply h
  exact ⟨(i,Symmetry.incident (shift t) i),⟨hi,ht⟩,by simp [height_move]⟩
theorem frame_independence (f g:(Inc→SU2)→ℂ) (mf:Measurable f) (mg:Measurable g):
    ∃B:Set ℝ,B.Countable ∧ ∀t∉B,IndepFun (f ∘ Symmetry.frame (shift t)) g (Infinite.edgeLaw Inc):=by
  obtain ⟨S,hs,F,hF,eF⟩:=countable_factor mf
  obtain ⟨T,ht,K,hK,eK⟩:=countable_factor mg
  refine ⟨conflicts S T,(hs.prod ht).image _,?_⟩;intro t safe
  let A:=Symmetry.incident (shift t) '' S
  let project (a:A→SU2) (i:S):=a ⟨Symmetry.incident (shift t) i.val,Set.mem_image_of_mem _ i.property⟩
  have mp:Measurable project:=measurable_pi_iff.mpr (fun _=>measurable_pi_apply _)
  have dis:=iIndepFun.indepFun_set A T (missed safe)
    (iIndepFun_infinitePi (P:=fun _:Inc=>H) (X:=fun _ (x:SU2)=>x) (fun _=>measurable_id)) (fun i=>measurable_pi_apply i)
  rw [eF,eK];exact dis.comp (hF.comp mp) hK
theorem observables (f g:(Edge→SU2)→ℂ) (mf:Measurable f) (mg:Measurable g):
    ∃B:Set ℝ,B.Countable ∧ ∀t∉B,IndepFun (f ∘ Symmetry.pull (shift t)) g Curved.law:=by
  obtain ⟨B,c,h⟩:=frame_independence (f ∘ observe) (g ∘ observe) (mf.comp observe_meas) (mg.comp observe_meas)
  refine ⟨B,c,?_⟩;intro t safe
  have same:(f ∘ Symmetry.pull (shift t)) ∘ observe=(f ∘ observe) ∘ Symmetry.frame (shift t):=funext (fun w=>congrArg f (Symmetry.lift _ w))
  have joint:IndepFun ((f ∘ Symmetry.pull (shift t)) ∘ observe) (g ∘ observe) (Infinite.edgeLaw Inc):=same ▸ h t safe
  apply indepFun_iff_measure_inter_preimage_eq_mul.mpr;intro s r ms mr
  have p:MeasurableSet ((f ∘ Symmetry.pull (shift t)) ⁻¹' s):=(mf.comp (Symmetry.law _).measurable) ms
  have q:=mg mr
  rw [←observe_law.map_eq,Measure.map_apply observe_meas (p.inter q),Measure.map_apply observe_meas p,Measure.map_apply observe_meas q]
  exact joint.measure_inter_preimage_eq_mul s r ms mr
#print axioms height_move
#print axioms observables
end LQG.Kinematics.Graph.Curved.Atlas.DiffVacuum

