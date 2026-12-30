import LQG.Kinematics.CarrierAutomorphisms
import LQG.Kinematics.AnalyticShearGauss
/-! Honest unitary representation of every ambient homeomorphism preserving the whole
maximal carriers of this mixed analytic atlas in both directions, and its descent to the entire Gauss
Hilbert subspace. The data are an actual homeomorphism, not a hypothesized
measure-preserving transformation of the space of connections. Local
reparametrizations or subdivisions that do not send whole carriers to
whole carriers are not included in this group statement. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.Symmetry
open PL MeasureTheory
open Infinite (edgeLaw)
set_option backward.isDefEq.respectTransparency false
def imageEdge (F:G) (e:Edge):Edge:=realize (dest F (track e)) (param F (track e) (initial e)) (param F (track e) (terminal e))
theorem endpoints (F:G) (e:Edge):start (imageEdge F e)=F.val (start e) ∧ finish (imageEdge F e)=F.val (finish e):=by
  obtain ⟨a,b⟩:=realize_ends (dest F (track e)) (param F (track e) (initial e)) (param F (track e) (terminal e))
  rw [actual,(end_points e).1] at a;rw [actual,(end_points e).2] at b;exact ⟨a,b⟩
def pull (F:G) (a:Edge→SU2):Edge→SU2:=a ∘ imageEdge F
def frame (F:G) (w:Inc→SU2):Inc→SU2:=w ∘ incident F
theorem frame_law (F:G):MeasurePreserving (frame F) (edgeLaw Inc) (edgeLaw Inc):=Cubic.reindex (flagEquiv F).toEmbedding
theorem lift (F:G) (w:Inc→SU2):pull F (observe w)=observe (frame F w):=by funext e;exact observe_realize w _ _ _
theorem law (F:G):MeasurePreserving (pull F) Curved.law Curved.law:=by
  have m:Measurable (pull F):=measurable_pi_iff.mpr (fun e=>measurable_pi_apply (imageEdge F e))
  refine ⟨m,?_⟩;rw [←observe_law.map_eq,Measure.map_map m observe_meas,
    show pull F ∘ observe=observe ∘ frame F from funext (lift F),←Measure.map_map observe_meas (frame_law F).measurable,(frame_law F).map_eq]
def U (F:G):Hilbert→ₗᵢ[ℂ]Hilbert:=Lp.compMeasurePreservingₗᵢ ℂ _ (law F)
private theorem eq_pull {A B:Type*} [MeasurableSpace A] [MeasurableSpace B] {μ:Measure A} {ν:Measure B}
    {f g:A→B} (hf:MeasurePreserving f μ ν) (hg:MeasurePreserving g μ ν) (v:Lp ℂ 2 ν) (e:f=g):
    Lp.compMeasurePreserving f hf v=Lp.compMeasurePreserving g hg v:=by subst g;rfl
theorem U_mul (F K:G) (v:Hilbert):U F (U K v)=U (F*K) v:=by
  apply test.injective
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ v))=Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ v)
  simp only [←Lp.compMeasurePreserving_comp_apply];apply eq_pull;funext w
  change pull K (pull F (observe w))=pull (F*K) (observe w)
  rw [lift,lift,lift];apply congrArg observe;funext i;exact congrArg w (incident_mul F K i)
theorem U_one (v:Hilbert):U 1 v=v:=by
  apply test.injective
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ v)=Lp.compMeasurePreserving _ _ v
  rw [←Lp.compMeasurePreserving_comp_apply];apply eq_pull;funext w
  change pull 1 (observe w)=observe w;rw [lift];apply congrArg observe;funext i;exact congrArg w (incident_one i)
def unitary (F:G):Hilbert≃ₗᵢ[ℂ]Hilbert:=LinearIsometryEquiv.ofSurjective (U F) (fun v=>⟨U F⁻¹ v,by rw [U_mul,mul_inv_cancel,U_one]⟩)
theorem gauge_cov (F:G) (g:Point→SU2) (a:Edge→SU2):
    pull F (graph.gauge g a)=graph.gauge (g ∘ F.val) (pull F a):=by
  funext e;change g (start (imageEdge F e))*a (imageEdge F e)*(g (finish (imageEdge F e)))⁻¹=_
  rw [(endpoints F e).1,(endpoints F e).2];rfl
theorem gauge_op (F:G) (g:Point→SU2) (v:Hilbert):
    gaugeOp g (U F v)=U F (gaugeOp (g ∘ F.val) v):=by
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ v)=Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ v)
  simp only [←Lp.compMeasurePreserving_comp_apply];apply eq_pull;exact funext (gauge_cov F g)
theorem maps_fixed (F:G) {v:Hilbert} (hv:v∈SpinChart.fixed):U F v∈SpinChart.fixed:=by intro g;rw [gauge_op,hv (g ∘ F.val)]
def fixedOp (F:G):SpinChart.fixed→ₗᵢ[ℂ]SpinChart.fixed where
  toFun u:=⟨U F u.val,maps_fixed F u.property⟩
  map_add' u v:=Subtype.ext (map_add (U F) _ _)
  map_smul' r u:=Subtype.ext (map_smul (U F) _ _)
  norm_map' u:=(U F).norm_map _
def fixedUnitary (F:G):SpinChart.fixed≃ₗᵢ[ℂ]SpinChart.fixed:=
  LinearIsometryEquiv.ofSurjective (fixedOp F) (fun v=>⟨fixedOp F⁻¹ v,by apply Subtype.ext;change U F (U F⁻¹ v.val)=v.val;rw [U_mul,mul_inv_cancel,U_one]⟩)
theorem fixed_mul (F K:G) (v:SpinChart.fixed):fixedUnitary F (fixedUnitary K v)=fixedUnitary (F*K) v:=Subtype.ext (U_mul F K v.val)
theorem fixed_one (v:SpinChart.fixed):fixedUnitary 1 v=v:=Subtype.ext (U_one v.val)
#print axioms law
#print axioms U_mul
#print axioms fixedUnitary
#print axioms fixed_mul
end LQG.Kinematics.Graph.Curved.Atlas.Symmetry
