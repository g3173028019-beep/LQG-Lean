import LQG.Kinematics.AnalyticShearGeometry
import LQG.Kinematics.NonseparableGauss
/-! The entire family of genuinely bent images of one triangle has joint
independent Haar holonomies, even conditional on the complete old PL
field. They share their closing PL side: simply treating disjoint loops
as independent would not prove this statement. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Shear
open MeasureTheory MeasureTheory.Measure PL
open LQG.Kinematics.Graph.Infinite (edgeLaw)
set_option backward.isDefEq.respectTransparency false
def ratio (f:Fin 2→SU2):SU2:=f 0*(f 1)⁻¹
theorem ratio_haar:MeasurePreserving ratio (edgeLaw (Fin 2)) H:=by
  have pair:MeasurePreserving (MeasurableEquiv.piFinTwo (fun _:Fin 2=>SU2)) (edgeLaw (Fin 2)) (H.prod H):=by
    simpa only [edgeLaw,infinitePi_eq_pi] using measurePreserving_piFinTwo (fun _:Fin 2=>H)
  have k:=contract_haar.comp (((MeasurePreserving.id H).prod reverse_haar).comp pair)
  convert k using 1;funext z;rfl
def follow (a:Edge→SU2) (s:Nonzero):SU2:=curvedArc a (track s 0)*(curvedArc a (track s 1))⁻¹
def loop (a:Edge→SU2) (s:Nonzero):SU2:=follow a s*a (.inl vertical)
theorem follow_law:MeasurePreserving (fun a:Edge→SU2=>(straightPart a,follow a)) law (PL.law.prod (edgeLaw Nonzero)):=by
  let eq:=MeasurableEquiv.curry Nonzero (Fin 2) SU2
  have rearr:MeasurePreserving eq (edgeLaw (Nonzero×Fin 2)) (infinitePi (fun _:Nonzero=>edgeLaw (Fin 2))):=
    ⟨eq.measurable,infinitePi_map_curry (fun (_:Nonzero) (_:Fin 2)=>H)⟩
  let prod (v:Nonzero→Fin 2→SU2) (s:Nonzero):=ratio (v s)
  have step:MeasurePreserving prod (infinitePi (fun _:Nonzero=>edgeLaw (Fin 2))) (edgeLaw Nonzero):=by
    refine ⟨measurable_pi_iff.mpr (fun s=>ratio_haar.measurable.comp (measurable_pi_apply s)),?_⟩
    unfold prod edgeLaw
    rw [infinitePi_map_pi (fun _:Nonzero=>infinitePi (fun _:Fin 2=>H)) (fun _=>ratio_haar.measurable)]
    exact congrArg infinitePi (funext (fun _:Nonzero=>ratio_haar.map_eq))
  have pres:=((MeasurePreserving.id PL.law).prod (step.comp (rearr.comp (Cubic.reindex trackEmb)))).comp every_arc
  convert pres using 1;funext a;apply Prod.ext
  · rfl
  · funext s;rfl
def close (a:Segment→SU2) (v:Nonzero→SU2) (s:Nonzero):=v s*a vertical
theorem close_law (a:Segment→SU2):MeasurePreserving (close a) (edgeLaw Nonzero) (edgeLaw Nonzero):=by
  have mp:MeasurePreserving (fun u:SU2=>u*a vertical) H H:=measurePreserving_mul_right H _
  refine ⟨measurable_pi_iff.mpr (fun s=>mp.measurable.comp (measurable_pi_apply s)),?_⟩
  unfold close edgeLaw;rw [infinitePi_map_pi (fun _:Nonzero=>H) (fun _=>mp.measurable),mp.map_eq]
theorem joint:MeasurePreserving (fun a:Edge→SU2=>(straightPart a,loop a)) law (PL.law.prod (edgeLaw Nonzero)):=by
  have cm:Measurable (Function.uncurry close):=measurable_pi_iff.mpr (fun s=>
    ((measurable_pi_apply s).comp measurable_snd).mul ((measurable_pi_apply vertical).comp measurable_fst))
  let k:=(MeasurePreserving.id PL.law).skew_product (g:=close) cm (Filter.Eventually.of_forall (fun a=>(close_law a).map_eq))
  exact k.comp follow_law
theorem old_joint (s:Nonzero):MeasurePreserving (fun a:Edge→SU2=>(straightPart a,loop a s)) law (PL.law.prod H):=by
  have ev:MeasurePreserving (fun v:Nonzero→SU2=>v s) (edgeLaw Nonzero) H:=measurePreserving_eval_infinitePi _ s
  exact ((MeasurePreserving.id PL.law).prod ev).comp joint
theorem covariance (s:Nonzero) (g:Point→SU2) (a:Edge→SU2):
    loop (Curved.graph.gauge g a) s=g (Wilson.p₀ 0)*loop a s*(g (Wilson.p₀ 0))⁻¹:=by
  obtain ⟨lo,li,ri,ro⟩:=endpoints s
  simp [loop,follow,curvedArc,arc,Graph.gauge,Curved.graph,start,finish,vertical,lo,li,ri,ro,mul_assoc]
theorem old_new_pair (s:Nonzero):MeasurePreserving (fun a:Edge→SU2=>(Wilson.face 0 (straightPart a),loop a s)) law (H.prod H):=by
  have k:=((Wilson.faceLaw 0).prod (MeasurePreserving.id H)).comp (old_joint s)
  simpa only [Function.comp_def,Prod.map,id_eq] using k
#print axioms joint
#print axioms covariance
#print axioms old_new_pair
end LQG.Kinematics.Graph.Curved.Shear
