import LQG.Kinematics.GlobalAnalyticRelabel
import LQG.Kinematics.CurvedGaugeChart
/-! The analytic transverse diffeomorphisms preserve the entire Gauss
sector, not only invariant single-trace loops. The local gauge group is
pulled back by the actual spatial map of endpoints. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas
open PL MeasureTheory
set_option backward.isDefEq.respectTransparency false
theorem gauge_covariant (η:XGraph) (g:Point→SU2) (a:Edge→SU2):
    pull η (graph.gauge g a)=graph.gauge (g ∘ spatial η) (pull η a):=by
  funext e
  change g (start (imageEdge η e))*a (imageEdge η e)*(g (finish (imageEdge η e)))⁻¹=_
  rw [(image_endpoints η e).1,(image_endpoints η e).2];rfl
theorem U_gauge (η:XGraph) (g:Point→SU2) (v:Hilbert):
    gaugeOp g (U η v)=U η (gaugeOp (g ∘ spatial η) v):=by
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ v)=Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ v)
  simp only [←Lp.compMeasurePreserving_comp_apply]
  apply same
  funext a;exact gauge_covariant η g a
where
  same {f k:(Edge→SU2)→Edge→SU2} (a:MeasurePreserving f Curved.law Curved.law) (b:MeasurePreserving k Curved.law Curved.law) (v:Hilbert) (e:f=k):
    Lp.compMeasurePreserving _ a v=Lp.compMeasurePreserving _ b v:=by subst k;rfl
theorem maps_fixed (η:XGraph) {u:Hilbert} (h:u∈SpinChart.fixed):U η u∈SpinChart.fixed:=by
  intro g;rw [U_gauge,h (g ∘ spatial η)]
def restricted (η:XGraph):SpinChart.fixed→ₗᵢ[ℂ]SpinChart.fixed where
  toFun u:=⟨U η u.val,maps_fixed η u.property⟩
  map_add' x y:=Subtype.ext (map_add (U η) _ _)
  map_smul' r x:=Subtype.ext (map_smul (U η) _ _)
  norm_map' x:=(U η).norm_map _
def gaussUnitary (η:XGraph):SpinChart.fixed≃ₗᵢ[ℂ]SpinChart.fixed:=
  LinearIsometryEquiv.ofSurjective (restricted η) (fun v=>⟨restricted (neg η) v,by
    apply Subtype.ext;change U η (U (neg η) v.val)=v.val;rw [U_mul,sum_neg,U_zero]⟩)
#print axioms gauge_covariant
#print axioms gaussUnitary
end LQG.Kinematics.Graph.Curved.Atlas
