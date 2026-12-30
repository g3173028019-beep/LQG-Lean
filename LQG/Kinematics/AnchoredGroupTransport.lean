import LQG.Kinematics.AnchoredSpatialGroup
import LQG.Kinematics.PinnedGaussCharts
/-! AL-preserving physical pullback of every anchored-arc diffeomorphism.
An edge between arbitrary parameter values is read as the inverse of
the transformed first based arc followed by the transformed second one. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.ArcDiff
open PL MeasureTheory
set_option backward.isDefEq.respectTransparency false
def reindex (F:G) (z:Pin.Seed):Pin.Seed:=z ∘ dest F
theorem seed_law (F:G):MeasurePreserving (reindex F) Pin.NZLaw Pin.NZLaw:=Cubic.reindex (perm F).toEmbedding
def field (F:G) (v:Edge→SU2):Edge→SU2:=Pin.conn (reindex F (Pin.record v))
theorem law (F:G):MeasurePreserving (field F) Curved.law Curved.law:=Pin.conn_law.comp ((seed_law F).comp Pin.record_law)
theorem segment (F:G) (v:Edge→SU2) (c:Track) (s t:ℝ):
    field F v (realize c s t)=(Pin.atParam (reindex F (Pin.record v)) c s)⁻¹*Pin.atParam (reindex F (Pin.record v)) c t:=Pin.segment .. 
theorem based (F:G) (v:Edge→SU2) (i:Pin.Flag):Pin.record (field F v) i=Pin.record v (dest F i):=congrFun (Pin.retrieve _) i
def localGauge (g:Point→SU2) (z:Pin.Seed) (i:Pin.Flag):SU2:=g (Pin.src i)*z i*(g (Pin.dst i))⁻¹
theorem gauge_record (g:Point→SU2) (v:Edge→SU2):Pin.record (graph.gauge g v)=localGauge g (Pin.record v):=by
  funext i
  change g (start (realize i.1 0 i.2))*v (realize i.1 0 i.2)*(g (finish (realize i.1 0 i.2)))⁻¹=_
  rw [(realize_ends ..).1,(realize_ends ..).2];rfl
theorem gauge_value (g:Point→SU2) (z:Pin.Seed) (c:Track) (t:ℝ):
    Pin.atParam (localGauge g z) c t=g (point c 0)*Pin.atParam z c t*(g (point c t))⁻¹:=by
  by_cases h:t=0
  · subst t;rw [Pin.at_zero,Pin.at_zero];group
  · rw [show t=(⟨t,h⟩:Pin.Nonzero).val from rfl,Pin.at_ne,Pin.at_ne];rfl
theorem gauge_conn (g:Point→SU2) (z:Pin.Seed):Pin.conn (localGauge g z)=graph.gauge g (Pin.conn z):=by
  funext e;change (Pin.atParam (localGauge g z) _ _)⁻¹*Pin.atParam (localGauge g z) _ _ =g (start e)*((Pin.atParam z _ _)⁻¹*Pin.atParam z _ _)*(g (finish e))⁻¹
  simp only [gauge_value,(end_points e).1,(end_points e).2];group
theorem reindex_gauge (F:G) (g:Point→SU2) (z:Pin.Seed):reindex F (localGauge g z)=localGauge (g ∘ F.val) (reindex F z):=by
  funext i;change g (Pin.src (dest F i))*z (dest F i)*(g (Pin.dst (dest F i)))⁻¹=_
  rw [(image_dest F i).src,(image_dest F i).dst];rfl
theorem covariance (F:G) (g:Point→SU2) (v:Edge→SU2):field F (graph.gauge g v)=graph.gauge (g ∘ F.val) (field F v):=by
  unfold field;rw [gauge_record,reindex_gauge,gauge_conn]
theorem on_connection (F:G) (z:Pin.Seed):field F (Pin.conn z)=Pin.conn (reindex F z):=by rw [field,Pin.retrieve]
#print axioms based
#print axioms covariance
#print axioms law
end LQG.Kinematics.Graph.Curved.Atlas.ArcDiff
