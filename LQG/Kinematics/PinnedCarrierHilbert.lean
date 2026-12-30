import LQG.Kinematics.PinnedCarrierMeasure
/-! A unitary *onto* independently normalized relative coordinates.
No uncountable intersection of full-measure events is used. The inverse
identity holds on all L² classes, not as an assertion of simultaneous
regularity for each representative of the raw connection space. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.Pin
open PL MeasureTheory
set_option backward.isDefEq.respectTransparency false
def record (a:Edge→SU2) (i:Flag):SU2:=a (realize i.1 0 i.2)
theorem record_meas:Measurable record:=measurable_pi_iff.mpr (fun i=>measurable_pi_apply _)
theorem segment (z:Seed) (c:Track) (s t:ℝ):conn z (realize c s t)=(atParam z c s)⁻¹*atParam z c t:=
  observe_realize (fun i=>atParam z i.1 i.2) c s t
theorem retrieve (z:Seed):record (conn z)=z:=by
  funext i;change conn z (realize i.1 0 i.2)=z i;rw [segment,at_zero,at_ne,inv_one,one_mul]
theorem record_law:MeasurePreserving record Curved.law NZLaw:=by
  refine ⟨record_meas,?_⟩;rw [←conn_law.map_eq,Measure.map_map record_meas conn_meas,show record ∘ conn=id from funext retrieve,Measure.map_id]
abbrev Wave:=Lp ℂ 2 NZLaw
def view:Hilbert→ₗᵢ[ℂ]Wave:=Lp.compMeasurePreservingₗᵢ ℂ _ conn_law
def lift:Wave→ₗᵢ[ℂ]Hilbert:=Lp.compMeasurePreservingₗᵢ ℂ _ record_law
theorem view_lift (v:Wave):view (lift v)=v:=by
  apply Lp.ext
  have a:=Lp.coeFn_compMeasurePreserving (lift v) conn_law
  have b:=conn_law.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving v record_law)
  filter_upwards [a,b] with z h g;exact h.trans (g.trans (congrArg v (retrieve z)))
theorem lift_view (v:Hilbert):lift (view v)=v:=view.injective (view_lift (view v))
def chart:Hilbert≃ₗᵢ[ℂ]Wave:=LinearIsometryEquiv.ofSurjective view (fun v=>⟨lift v,view_lift v⟩)
#print axioms record_law
#print axioms view_lift
#print axioms lift_view
end LQG.Kinematics.Graph.Curved.Atlas.Pin

