import LQG.Kinematics.NonredundantFlags
import LQG.Kinematics.AnalyticFiberShears
import LQG.Kinematics.CurvedGaussSector
/-! The full mixed analytic AL field, not just selected Wilson loops,
is covariant under the analytic transverse shear group. This includes
all nonlinear→linear and linear→nonlinear carrier transitions. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas
open PL MeasureTheory
open Infinite (edgeLaw)
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
def realize (j:Track) (s t:ℝ):Edge:=if h:linear j then line (point j s) (point j t) else arc (curved j h) s t
theorem realize_ends (j:Track) (s t:ℝ):start (realize j s t)=point j s ∧ finish (realize j s t)=point j t:=by
  by_cases h:linear j
  · simp [realize,h,line,start,finish]
  · simp [realize,h,arc,start,finish,curved_point]
theorem select_linear (j:Track) (lin:linear j) {s t:ℝ} (st:s≠t):straight (point j s) (point j t)=j:=by
  apply support_injective
  have ne:point j s≠point j t:=fun e=>st (point_inj j e)
  rw [linear_support (is_linear ..),straight_carrier ne,carrier_eq lin st,linear_support lin]
theorem observe_realize (w:Inc→SU2) (j:Track) (s t:ℝ):observe w (realize j s t)=(w (j,s))⁻¹*w (j,t):=by
  by_cases h:linear j
  · by_cases st:s=t
    · subst t;simp [observe,realize,h,initial,terminal,start,finish,line]
    · simp only [observe,realize,dif_pos h,line,track,initial,terminal,start,finish,select_linear j h st,coord_point]
  · change _=(w (j,s))⁻¹*w (j,t)
    simp only [observe,realize,dif_neg h,arc,track,initial,terminal,start,finish]
    change (w (.X (XGraph.ofCurve (curved j h)),s))⁻¹*w (.X (XGraph.ofCurve (curved j h)),t)=_
    rw [curved_track j h]
def imageEdge (η:XGraph) (e:Edge):Edge:=realize (move η (track e)) (reparam η (track e) (initial e)) (reparam η (track e) (terminal e))
theorem image_endpoints (η:XGraph) (e:Edge):start (imageEdge η e)=spatial η (start e) ∧ finish (imageEdge η e)=spatial η (finish e):=by
  obtain ⟨a,b⟩:=realize_ends (move η (track e)) (reparam η (track e) (initial e)) (reparam η (track e) (terminal e))
  rw [geometric,(end_points e).1] at a;rw [geometric,(end_points e).2] at b
  exact ⟨a,b⟩
def pull (η:XGraph) (a:Edge→SU2):Edge→SU2:=a ∘ imageEdge η
def frames (η:XGraph) (w:Inc→SU2):Inc→SU2:=w ∘ incident η
theorem frames_law (η:XGraph):MeasurePreserving (frames η) (edgeLaw Inc) (edgeLaw Inc):=
  Cubic.reindex (incidenceEquiv η).toEmbedding
theorem pull_observe (η:XGraph) (w:Inc→SU2):pull η (observe w)=observe (frames η w):=by
  funext e;exact observe_realize w _ _ _
theorem pull_law (η:XGraph):MeasurePreserving (pull η) Curved.law Curved.law:=by
  have m:Measurable (pull η):=measurable_pi_iff.mpr (fun e=>measurable_pi_apply (imageEdge η e))
  refine ⟨m,?_⟩;rw [←observe_law.map_eq,Measure.map_map m observe_meas,
    show pull η ∘ observe=observe ∘ frames η from funext (pull_observe η),←Measure.map_map observe_meas (frames_law η).measurable,(frames_law η).map_eq]
theorem frames_mul (η θ:XGraph) (w:Inc→SU2):frames η (frames θ w)=frames (sum θ η) w:=by
  funext i;exact congrArg w (incident_sum θ η i)
theorem frames_unit (w:Inc→SU2):frames zero w=w:=by funext i;exact congrArg w (incident_zero i)
def U (η:XGraph):Curved.Hilbert→ₗᵢ[ℂ]Curved.Hilbert:=Lp.compMeasurePreservingₗᵢ ℂ _ (pull_law η)
private theorem eq_pull {A B:Type*} [MeasurableSpace A] [MeasurableSpace B] {μ:Measure A} {ν:Measure B}
    {f g:A→B} (hf:MeasurePreserving f μ ν) (hg:MeasurePreserving g μ ν) (v:Lp ℂ 2 ν) (e:f=g):
    Lp.compMeasurePreserving f hf v=Lp.compMeasurePreserving g hg v:=by subst g;rfl
def test:Curved.Hilbert→ₗᵢ[ℂ]Lp ℂ 2 (edgeLaw Inc):=Lp.compMeasurePreservingₗᵢ ℂ _ observe_law
theorem U_mul (η θ:XGraph) (u:Curved.Hilbert):U η (U θ u)=U (sum η θ) u:=by
  apply test.injective
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ u))=Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ u)
  simp only [←Lp.compMeasurePreserving_comp_apply];apply eq_pull;funext w
  change pull θ (pull η (observe w))=pull (sum η θ) (observe w)
  rw [pull_observe,pull_observe,pull_observe,frames_mul]
theorem U_zero (u:Curved.Hilbert):U zero u=u:=by
  apply test.injective
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ u)=Lp.compMeasurePreserving _ _ u
  rw [←Lp.compMeasurePreserving_comp_apply];apply eq_pull;funext w
  exact (pull_observe zero w).trans (congrArg observe (frames_unit w))
def unitary (η:XGraph):Curved.Hilbert≃ₗᵢ[ℂ]Curved.Hilbert:=
  LinearIsometryEquiv.ofSurjective (U η) (fun v=>⟨U (neg η) v,by rw [U_mul,sum_neg,U_zero]⟩)
#print axioms image_endpoints
#print axioms pull_law
#print axioms U_mul
#print axioms unitary
end LQG.Kinematics.Graph.Curved.Atlas
