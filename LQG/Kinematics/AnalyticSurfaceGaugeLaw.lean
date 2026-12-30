import LQG.Kinematics.AnalyticSurfaceUnitary
/-! Gauge covariance of an actual nonabelian surface flux, on the whole
mixed analytic AL Hilbert space. Internal rotations at punctures must be
conjugated by the gauge rotation at the *same geometric point*. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.GeneralSurface
open PL MeasureTheory
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
def adj (g h:Point→SU2) (p:Point):SU2:=g p*h p*(g p)⁻¹
theorem pulse_gauge (S:Level) (p:ℝ) (g h:Point→SU2) (a:Edge→SU2):
    Flux.pulse S p (adj g h) (graph.gauge g a)=graph.gauge g (Flux.pulse S p h a):=by
  funext E;rcases E with e|⟨c,s,t⟩
  · rfl
  · by_cases l:Flux.active S p (c,s) <;> by_cases r:Flux.active S p (c,t) <;>
      simp only [Flux.pulse,l,r,ite_true,ite_false,Flux.insertAt,Graph.gauge,graph,arc,start,finish,adj] <;> group
theorem batch_gauge (S:Level) (P:List ℝ) (g h:Point→SU2) (a:Edge→SU2):
    Flux.batch S (adj g h) P (graph.gauge g a)=graph.gauge g (Flux.batch S h P a):=by
  induction P with | nil=>rfl | cons p ps ih=>simp only [Flux.batch,ih,pulse_gauge]
theorem curved_gauge (S:Level) (g h:Point→SU2) (a:Edge→SU2):
    Flux.all S (adj g h) (graph.gauge g a)=graph.gauge g (Flux.all S h a):=by
  funext E;rcases E with e|q
  · rfl
  · exact congrFun (batch_gauge S ((contacts S q).sort (·≤·)) g h a) (.inr q)
theorem virtual_gauge {L:Line} (D:Param L) (g:Point→SU2) (a:Segment→SU2) (q:Request):
    Flux.Agree q (virtual D (PL.segments.gauge g a)) (graph.gauge (profile D g) (virtual D a)):=by
  intro s _ t _;rfl
theorem old_gauge (S:Level) (g h:Point→SU2) (a:Segment→SU2):
    rotate S (adj g h) (PL.segments.gauge g a)=PL.segments.gauge g (rotate S h a):=by
  funext e;by_cases eq:e.1=e.2
  · change rotate S (adj g h) (PL.segments.gauge g a) e=g e.1*rotate S h a e*(g e.2)⁻¹
    simp only [rotate,dif_pos eq];rfl
  let D:=lineChart e eq;let q:=request D e;let S':=virtualLevel D S
  let G:=profile D g;let K:=profile D h;let b:=virtual D a
  change rotate S (adj g h) (PL.segments.gauge g a) e=g e.1*rotate S h a e*(g e.2)⁻¹
  simp only [rotate,dif_neg eq]
  change Flux.all S' (adj G K) (virtual D (PL.segments.gauge g a)) (.inr q)=g e.1*(Flux.all S' K b (.inr q))*(g e.2)⁻¹
  rw [Flux.all_agree S' (adj G K) q (virtual_gauge D g a q),curved_gauge]
  change g (D.embed (D.time e.1))*(Flux.all S' K b (.inr q))*(g (D.embed (D.time e.2)))⁻¹=_
  rw [D.embed_time _ (left_mem_affineSpan_pair ..),D.embed_time _ (right_mem_affineSpan_pair ..)]
theorem surface_gauge (S:Level) (g h:Point→SU2) (a:Edge→SU2):
    surface S (adj g h) (graph.gauge g a)=graph.gauge g (surface S h a):=by
  funext E;rcases E with e|q
  · exact congrFun (old_gauge S g h (straightPart a)) e
  · exact congrFun (curved_gauge S g h a) (.inr q)
theorem U_gauge (S:Level) (g h:Point→SU2) (u:Hilbert):
    gaugeOp g (U S (adj g h) u)=U S h (gaugeOp g u):=by
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ u)=Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ u)
  rw [←Lp.compMeasurePreserving_comp_apply,←Lp.compMeasurePreserving_comp_apply]
  have eq:surface S (adj g h) ∘ graph.gauge g=graph.gauge g ∘ surface S h:=funext (surface_gauge S g h)
  apply pull_eq _ _ u eq
where
  pull_eq {f k:(Edge→SU2)→Edge→SU2} (a:MeasurePreserving f Curved.law Curved.law) (b:MeasurePreserving k Curved.law Curved.law) (v:Hilbert) (e:f=k):
    Lp.compMeasurePreserving _ a v=Lp.compMeasurePreserving _ b v:=by subst k;rfl
#print axioms surface_gauge
#print axioms U_gauge
end LQG.Kinematics.Graph.Curved.GeneralSurface
