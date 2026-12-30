import LQG.Kinematics.PiecewiseSpatialShear
/-! A cut-and-compose action on the full mixed AL field. Each transformed
edge is represented by a concatenation of true atlas arcs; a crossing
edge uses a genuine junction. Pinned Haar transport proves the law. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.Seam
open PL MeasureTheory
set_option backward.isDefEq.respectTransparency false
def permute (a:ℝ) (z:Pin.Seed):Pin.Seed:=z ∘ shift a
theorem permute_law (a:ℝ):MeasurePreserving (permute a) Pin.NZLaw Pin.NZLaw:=Cubic.reindex (perm a).toEmbedding
theorem time0 (a:ℝ) (c:Track):time a c 0=0:=by cases c <;> simp [time]
theorem anchored (a:ℝ) (z:Pin.Seed) (c:Track) (t:ℝ):Pin.atParam (permute a z) c t=Pin.atParam z (carrier a c t) (time a c t):=by
  by_cases h:t=0
  · subst t;rw [time0,Pin.at_zero,Pin.at_zero]
  · change Pin.atParam (permute a z) c (⟨t,h⟩:Pin.Nonzero)=Pin.atParam z (carrier a c t) (⟨_,time_nonzero a c ⟨t,h⟩⟩:Pin.Nonzero)
    rw [Pin.at_ne,Pin.at_ne];rfl
def leg (a:ℝ) (c:Track) (t:ℝ):Edge:=realize (carrier a c t) 0 (time a c t)
theorem basepoint (a:ℝ) (c:Track) (t:ℝ):point (carrier a c t) 0=spatial a (point c 0):=by
  cases c with
  | X d=>by_cases h:0<t <;> funext i <;> fin_cases i <;> simp [carrier,h,point,spatial,xp,amp]
  | Y x m b=>exact (by simpa [carrier,time] using real_image a (.Y x m b) 0)
  | Z x y=>exact real_image a (.Z x y) 0
theorem ends (a:ℝ) (c:Track) (t:ℝ):
    start (leg a c t)=spatial a (point c 0) ∧ finish (leg a c t)=spatial a (point c t):=by
  have h:=realize_ends (carrier a c t) 0 (time a c t);rw [basepoint,real_image] at h;exact h
def field (a:ℝ) (v:Edge→SU2) (e:Edge):SU2:=(v (leg a (track e) (initial e)))⁻¹*v (leg a (track e) (terminal e))
theorem meas (a:ℝ):Measurable (field a):=measurable_pi_iff.mpr (fun _=>(measurable_pi_apply _).inv.mul (measurable_pi_apply _))
theorem lift (a:ℝ) (z:Pin.Seed):field a (Pin.conn z)=Pin.conn (permute a z):=by
  funext e;rw [field,leg,leg,Pin.segment,Pin.segment,Pin.at_zero,Pin.at_zero,inv_one,one_mul,one_mul]
  change _=(Pin.atParam (permute a z) _ _)⁻¹*Pin.atParam (permute a z) _ _;rw [anchored,anchored]
theorem law (a:ℝ):MeasurePreserving (field a) Curved.law Curved.law:=by
  refine ⟨meas a,?_⟩
  rw [←Pin.conn_law.map_eq,Measure.map_map (meas a) Pin.conn_meas,
    show field a ∘ Pin.conn=Pin.conn ∘ permute a from funext (lift a),←Measure.map_map Pin.conn_meas (permute_law a).measurable,(permute_law a).map_eq]
theorem covariance (a:ℝ) (g:Point→SU2) (v:Edge→SU2):
    field a (graph.gauge g v)=graph.gauge (g ∘ spatial a) (field a v):=by
  funext e
  unfold field Graph.gauge graph;dsimp only [Function.comp_apply]
  rw [(ends _ _ _).1,(ends _ _ _).2,(ends _ _ _).1,(ends _ _ _).2,(end_points e).1,(end_points e).2];group
#print axioms lift
#print axioms law
#print axioms covariance
end LQG.Kinematics.Graph.Curved.Atlas.Seam

