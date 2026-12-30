import LQG.Kinematics.CurvedGraphHaar
/-! A single joint independence result not available on the original PL
space: for *every* nonlinear analytic carrier, follow its genuine curved
arc from parameter 0 to 1 and return by its straight chord. The entire
family of closed holonomies is independent Haar even conditional on the
entire old polygonal connection. Intersections at vertices do not create
spurious identifications of tangent germs. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved
open MeasureTheory MeasureTheory.Measure PL
open LQG.Kinematics.Graph.Infinite (edgeLaw)
set_option backward.isDefEq.respectTransparency false
def endpoints:Fin 2 ↪o ℝ:=OrderEmbedding.ofStrictMono (fun i:Fin 2=>(i.val:ℝ)) (fun _ _ h=>Nat.cast_lt.mpr h)
def every:Mesh AnalyticCurve where
  c:=Function.Embedding.refl _
  len _:=1
  t _:=endpoints
def pick:AnalyticCurve ↪ every.Atom:=⟨fun c=>⟨c,(0:Fin 1)⟩,fun _ _ e=>congrArg Sigma.fst e⟩
def curvedArc (a:Edge→SU2) (c:AnalyticCurve):SU2:=a (arc c 0 1)
theorem every_arc : MeasurePreserving (fun a:Edge→SU2=>(straightPart a,curvedArc a)) Curved.law (PL.law.prod (edgeLaw AnalyticCurve)):=by
  have R:=((MeasurePreserving.id PL.law).prod (Cubic.reindex pick)).comp every.mixed_law
  convert R using 1
  funext a;apply Prod.ext
  · rfl
  · funext c
    change a (arc c 0 1)=a (arc c ((0:ℕ):ℝ) ((1:ℕ):ℝ))
    norm_num
def chord (c:AnalyticCurve):Segment:=(aSite c 1,aSite c 0)
def loopHol (a:Edge→SU2) (c:AnalyticCurve):=curvedArc a c*a (.inl (chord c))
def closeArc (v:Segment→SU2) (g:AnalyticCurve→SU2) (c:AnalyticCurve):=g c*v (chord c)
theorem close_pres (v:Segment→SU2):MeasurePreserving (closeArc v) (edgeLaw AnalyticCurve) (edgeLaw AnalyticCurve):=by
  have mp (c:AnalyticCurve):MeasurePreserving (fun x:SU2=>x*v (chord c)) H H:=measurePreserving_mul_right H _
  refine ⟨measurable_pi_iff.mpr (fun c=>(mp c).measurable.comp (measurable_pi_apply c)),?_⟩
  unfold closeArc edgeLaw;rw [infinitePi_map_pi (fun _:AnalyticCurve=>H) (fun c=>(mp c).measurable)];simp_rw [(mp _).map_eq]
theorem all_loops : MeasurePreserving (fun a:Edge→SU2=>(straightPart a,loopHol a)) Curved.law (PL.law.prod (edgeLaw AnalyticCurve)):=by
  have cm:Measurable (Function.uncurry closeArc):=measurable_pi_iff.mpr (fun c=>
    ((measurable_pi_apply c).comp measurable_snd).mul ((measurable_pi_apply (chord c)).comp measurable_fst))
  have skew:MeasurePreserving (fun z:(Segment→SU2)×(AnalyticCurve→SU2)=>(z.1,closeArc z.1 z.2))
      (PL.law.prod (edgeLaw AnalyticCurve)) (PL.law.prod (edgeLaw AnalyticCurve)):=
    (MeasurePreserving.id PL.law).skew_product cm (Filter.Eventually.of_forall (fun v=>(close_pres v).map_eq))
  exact skew.comp every_arc
theorem gauge_loop (g:Point→SU2) (a:Edge→SU2) (c:AnalyticCurve):
    loopHol (graph.gauge g a) c=g (aSite c 0)*loopHol a c*(g (aSite c 0))⁻¹:=by
  simp [loopHol,curvedArc,arc,Graph.gauge,graph,chord,start,finish,mul_assoc]
theorem single_loop (c:AnalyticCurve):MeasurePreserving (fun a:Edge→SU2=>loopHol a c) Curved.law H:=by
  have e:MeasurePreserving (fun b:AnalyticCurve→SU2=>b c) (edgeLaw AnalyticCurve) H:=measurePreserving_eval_infinitePi (fun _=>H) c
  exact e.comp (measurePreserving_snd.comp all_loops)
theorem joint_pl_loop (c:AnalyticCurve):
    MeasurePreserving (fun a:Edge→SU2=>(straightPart a,loopHol a c)) Curved.law (PL.law.prod H):=by
  have e:MeasurePreserving (fun b:AnalyticCurve→SU2=>b c) (edgeLaw AnalyticCurve) H:=measurePreserving_eval_infinitePi (fun _=>H) c
  exact ((MeasurePreserving.id PL.law).prod e).comp all_loops
#print axioms all_loops
#print axioms joint_pl_loop
#print axioms gauge_loop
end LQG.Kinematics.Graph.Curved
