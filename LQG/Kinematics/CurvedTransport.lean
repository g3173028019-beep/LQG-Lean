import LQG.Kinematics.AnalyticSpatialArcs
/-! A single probability space for all original polygonal paths together
with all global real-analytic graph arcs in the class specified in
AnalyticSpatialArcs. Independent Haar frames belong to analytic
*carriers*, not to intersections; consequently a mixed closed loop
need not telescope to the identity. Every affine-segment observable
retains its existing law, even jointly for the full uncountable system. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved
open MeasureTheory MeasureTheory.Measure PL
open LQG.Kinematics.Graph.Infinite (edgeLaw)
set_option backward.isDefEq.respectTransparency false
abbrev Edge:=PL.Segment ⊕ (AnalyticCurve × ℝ × ℝ)
def line (p q:Point):Edge:=.inl (p,q)
def arc (c:AnalyticCurve) (s t:ℝ):Edge:=.inr (c,s,t)
def start : Edge→Point
  | .inl (p,_)=>p
  | .inr (c,s,_)=>aSite c s
def finish : Edge→Point
  | .inl (_,q)=>q
  | .inr (c,_,t)=>aSite c t
def graph:Graph Point Edge:=⟨start,finish⟩
abbrev Flags:=AnalyticCurve × ℝ
abbrev Seed:=PL.Frames × (Flags→SU2)
def seedLaw:Measure Seed:=(edgeLaw PL.Flag).prod (edgeLaw Flags)
instance seed_probability:IsProbabilityMeasure seedLaw:=inferInstanceAs (IsProbabilityMeasure ((edgeLaw PL.Flag).prod (edgeLaw Flags)))
def connection (v:Seed):Edge→SU2
  | .inl e=>PL.field v.1 e
  | .inr (c,s,t)=>(v.2 (c,s))⁻¹*v.2 (c,t)
theorem measurable_connection:Measurable connection:=by
  apply measurable_pi_iff.mpr
  rintro (e|⟨c,s,t⟩)
  · exact ((measurable_pi_apply e).comp PL.measurable_field).comp measurable_fst
  · have ev (p:Flags):Measurable (fun v:Seed=>v.2 p):=(measurable_pi_apply p).comp measurable_snd
    exact (ev (c,s)).inv.mul (ev (c,t))
def law:Measure (Edge→SU2):=seedLaw.map connection
instance probability:IsProbabilityMeasure law:=(Measure.isProbabilityMeasure_map_iff measurable_connection.aemeasurable).mpr inferInstance
theorem connection_law:MeasurePreserving connection seedLaw law:=⟨measurable_connection,rfl⟩
theorem arc_join (v:Seed) (c:AnalyticCurve) (s t u:ℝ):
    connection v (arc c s t)*connection v (arc c t u)=connection v (arc c s u):=by simp [connection,arc,mul_assoc]
theorem arc_flip (v:Seed) (c:AnalyticCurve) (s t:ℝ):connection v (arc c t s)=(connection v (arc c s t))⁻¹:=by simp [connection,arc]
theorem path_comp {x y z:Point} (p:graph.Walk x y) (q:graph.Walk y z) (v:Seed):
    (p.append q).eval (connection v)=p.eval (connection v)*q.eval (connection v):=p.eval_append _ _
theorem path_reverse {x y:Point} (p:graph.Walk x y) (v:Seed):
    p.rev.eval (connection v)=(p.eval (connection v))⁻¹:=p.eval_rev _

def straightPart (a:Edge→SU2) (e:PL.Segment):SU2:=a (.inl e)
theorem straight_law:MeasurePreserving straightPart law PL.law:=by
  have m:Measurable straightPart:=measurable_pi_iff.mpr (fun s=>measurable_pi_apply (Sum.inl s:Edge))
  refine ⟨m,?_⟩;rw [law,Measure.map_map m measurable_connection]
  have old:MeasurePreserving PL.field (edgeLaw PL.Flag) PL.law:=⟨PL.measurable_field,rfl⟩
  exact (old.comp (measurePreserving_fst (μ:=edgeLaw PL.Flag) (ν:=edgeLaw Flags))).map_eq
def gaugeSeed (g:Point→SU2) (v:Seed):Seed:=(PL.shift g v.1,fun p=>v.2 p*(g (aSite p.1 p.2))⁻¹)
theorem gauge_seed (g:Point→SU2):MeasurePreserving (gaugeSeed g) seedLaw seedLaw:=by
  let m (i:Flags):MeasurePreserving (fun h:SU2=>h*(g (aSite i.1 i.2))⁻¹) H H:=measurePreserving_mul_right H _
  have new:MeasurePreserving (fun b:Flags→SU2=>fun i=>b i*(g (aSite i.1 i.2))⁻¹) (edgeLaw Flags) (edgeLaw Flags):=by
    refine ⟨measurable_pi_iff.mpr (fun i=>(m i).measurable.comp (measurable_pi_apply _)),?_⟩
    rw [edgeLaw,infinitePi_map_pi (fun _:Flags=>H) (fun i=>(m i).measurable)];simp_rw [(m _).map_eq]
  exact (PL.shift_haar g).prod new
theorem gauge_connection (g:Point→SU2) (v:Seed):connection (gaugeSeed g v)=graph.gauge g (connection v):=by
  funext e;rcases e with e|⟨c,s,t⟩
  · exact congrFun (PL.gauge_field g v.1) e
  · simp [connection,gaugeSeed,Graph.gauge,graph,start,finish,mul_assoc]
theorem gauge_law (g:Point→SU2):MeasurePreserving (graph.gauge g) law law:=by
  have m:Measurable (graph.gauge g):=measurable_pi_iff.mpr (fun i=>(measurable_const.mul (measurable_pi_apply i)).mul measurable_const)
  refine ⟨m,?_⟩;rw [law,Measure.map_map m measurable_connection,show graph.gauge g ∘ connection=connection ∘ gaugeSeed g from funext (fun v=>(gauge_connection g v).symm),←Measure.map_map measurable_connection (gauge_seed g).measurable,(gauge_seed g).map_eq]
#print axioms straight_law
#print axioms arc_join
#print axioms gauge_law
end LQG.Kinematics.Graph.Curved
