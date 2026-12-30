import LQG.Kinematics.IntrinsicHolonomyCylinderDensity
/-! Each competitor obeying path composition almost surely for each
individual triple admits a simultaneous frame realization in law.
No uncountable intersection of probability-one events is used, and the
constructed frames need not be Haar or independent. -/
noncomputable section
namespace LQG.Kinematics.Graph.AnalyticLines.Candidate
open PL Set MeasureTheory MeasureTheory.Measure
set_option backward.isDefEq.respectTransparency false
def ComposeLaw (ν:Measure Connection):Prop:=∀c s t u,∀ᵐ A∂ν,A (atPoint c s t)*A (atPoint c t u)=A (atPoint c s u)
def pin (A:Connection) (i:Flag):SU2:=A (atPoint i.c 0 ((chart i.c).clock i.x))
theorem pin_meas:Measurable pin:=measurable_pi_iff.mpr (fun _=>measurable_pi_apply _)
theorem endpoint_arc (e:Arc):atPoint e.c ((chart e.c).clock e.start) ((chart e.c).clock e.finish)=e:=by
  apply Arc.ext
  · rfl
  · exact eval _ e.beg
  · exact eval _ e.stop
theorem recover (ν:Measure Connection) (h:ComposeLaw ν) (e:Arc):
    ∀ᵐ A∂ν,observe (pin A) e=A e:=by
  filter_upwards [h e.c 0 ((chart e.c).clock e.start) ((chart e.c).clock e.finish)] with A eq
  change (A (atPoint e.c 0 ((chart e.c).clock e.start)))⁻¹*A (atPoint e.c 0 ((chart e.c).clock e.finish))=A e
  rw [←eq,inv_mul_cancel_left,endpoint_arc]
theorem represented (ν:Measure Connection) [IsFiniteMeasure ν] (h:ComposeLaw ν):(ν.map pin).map observe=ν:=by
  let P(J:Finset Arc):=ν.map (J.restrict (π:=fun _:Arc=>SU2))
  apply IsProjectiveLimit.unique (α:=fun _:Arc=>SU2) (P:=P) _ (fun _=>rfl)
  intro J
  have m:Measurable (J.restrict (π:=fun _:Arc=>SU2)):=measurable_pi_iff.mpr (fun i=>measurable_pi_apply _)
  rw [Measure.map_map m observe_meas,Measure.map_map (m.comp observe_meas) pin_meas]
  apply Measure.map_congr
  have each:∀i:J,∀ᵐ A∂ν,observe (pin A) i.val=A i.val:=fun i=>recover ν h i.val
  filter_upwards [ae_all_iff.mpr each] with A eq;exact funext eq
theorem true_composition:ComposeLaw law:=by
  intro c s t u
  let B:={A:Connection|A (atPoint c s t)*A (atPoint c t u)=A (atPoint c s u)}
  have ev (e:Arc):Measurable (fun A:Connection=>A e):=measurable_pi_apply _
  have m:MeasurableSet B:=measurableSet_eq_fun ((ev (atPoint c s t)).mul (ev (atPoint c t u))) (ev (atPoint c s u))
  apply (ae_map_iff observe_meas.aemeasurable m).mpr
  exact Filter.Eventually.of_forall (fun w=>by change ((w (atPoint c s t).src)⁻¹*w (atPoint c s t).dst)*((w (atPoint c t u).src)⁻¹*w (atPoint c t u).dst)=(w (atPoint c s u).src)⁻¹*w (atPoint c s u).dst;simp only [Arc.src,Arc.dst,atPoint];group)
#print axioms represented
#print axioms true_composition
end LQG.Kinematics.Graph.AnalyticLines.Candidate
