import LQG.Kinematics.AnalyticMeshManifoldNamedHaar
import LQG.Kinematics.AnalyticMeshManifoldRealMagneticAL
import LQG.Kinematics.UniqueSmoothFluxMeasure
/-! Pinned matrix integration. For each arbitrary manifold cylinder the
physical independent subarcs used to reconstruct it carry the full
product-Haar law on the very same AL probability, not an abstract chart.
Thus its finite-graph Peter--Weyl state and area operators embed
isometrically and no Haar weighting of overlapping coarse arcs is assumed. -/
noncomputable section
namespace LQG.Kinematics.Graph.ManifoldAL.SpatialPW
open Set MeasureTheory PL
open LQG.Kinematics.AnalyticMesh LQG.Kinematics.AnalyticMesh.ManifoldReal
open GeneralAnalyticAL (cube tupleQuat transported toMove)
open WilsonMatrix.HiddenLink (quaternion)
open ArcMarginals (readTuple codedTuple measurable_tuple tuple_injective)
variable {M:Type}[TopologicalSpace M][T2Space M][ChartedSpace Three M]
attribute [local instance] Classical.decEq
def hols (J:Finset (Arc M))(A:Arc M→SU2)(a:Links J):SU2:=A (physical J a)
theorem hols_meas (J:Finset (Arc M)):Measurable (hols J):=measurable_pi_iff.mpr fun a=>measurable_pi_apply _
theorem actual_samples {K:Type}(J:Finset (Arc M))(e:K→J)(ps:List K)
 (disj:ps.Pairwise (fun a b=>AtlasGeom.endpointOnly (e a).val.edge (e b).val.edge)):
 MeasurePreserving (fun A:Arc M→SU2=>readTuple (fun k=>A (e k).val) ps) law (cube ps.length).law:=by
 let p:=fun k=> (⟨(e k).val.edge,includes J (e k)⟩:AtlasGeom.QueryArc (edges J))
 obtain ⟨c,rule⟩:=AtlasGeom.named_arc_product (mesh J) ps p disj
 let grab:=fun x:J→SU2=>readTuple (fun t=>x (e t)) ps
 have meas:Measurable grab:=measurable_tuple _ (fun a=>measurable_pi_apply (e a)) ps
 have diag:grab∘(chart J).observe=(toMove c).project:=by
   funext x;apply tuple_injective;rw [transported,rule];change tupleQuat _ (readTuple _ ps)=_
   rw [codedTuple];exact HaarCircuit.pack_on ps _ _ fun k _=>evaluated_chart J (e k) x
 have m:MeasurePreserving grab (chart J).law (cube ps.length).law:=by
   refine ⟨meas,?_⟩;change ((chart J).edges.law.map (chart J).observe).map grab=_
   rw [Measure.map_map meas (chart J).meas,diag];exact (toMove c).preserves.map_eq
 exact m.comp (actual_marginals J)
def tensorRead {I:Type}(f:I→C(SU2,ℂ)):(ps:List I)→(cube ps.length).Config→ℂ
 | [],_=>1 | a::ps,z=>f a z.1*tensorRead f ps z.2
theorem tensor_meas {I:Type}(f:I→C(SU2,ℂ))(ps:List I):Measurable (tensorRead f ps):=by
 induction ps with
 | nil=>exact measurable_const
 | cons a ps ih=>exact ((f a).continuous.measurable.comp measurable_fst).mul (ih.comp measurable_snd)
theorem on_point {I:Type}(f:I→C(SU2,ℂ))(ps:List I)(x:I→SU2):
 tensorRead f ps (readTuple x ps)=(ps.map (fun i=>f i (x i))).prod:=by
 induction ps with
 | nil=>rfl
 | cons a ps ih=>change f a (x a)*tensorRead f ps (readTuple x ps)=_;rw [ih];rfl
theorem on_law {I:Type}(f:I→C(SU2,ℂ))(ps:List I):
 (∫z,tensorRead f ps z ∂(cube ps.length).law)=(ps.map (fun i=>∫u,f i u ∂H)).prod:=by
 induction ps with
 | nil=>simp [tensorRead]
 | cons a ps ih=>
   change (∫z:SU2×(cube ps.length).Config,f a z.1*tensorRead f ps z.2 ∂H.prod (cube ps.length).law)=_
   rw [integral_prod_mul,ih];rfl
theorem factor (J:Finset (Arc M))(f:Links J→C(SU2,ℂ)):
 (∫A,(∏a,f a (hols J A a)) ∂law)=∏a,∫u,f a u ∂H:=by
 let ps:=(Finset.univ:Finset (Links J)).toList
 have apart':ps.Pairwise (fun a b=>AtlasGeom.endpointOnly (physical J a).edge (physical J b).edge):=
   (Finset.nodup_toList _).imp (fun ne=>apart J ne)
 have m:=actual_samples (enlarged J) (link J) ps apart'
 have eq:=m.integral_comp (tensor_meas f ps).aestronglyMeasurable
 simpa only [Function.comp_def,on_point,on_law,ps,Finset.prod_map_toList,hols,link] using eq
theorem physical_product (J:Finset (Arc M)):MeasurePreserving (hols J) law (graphHaar (Links J)):=by
 refine ⟨hols_meas J,?_⟩
 let E:=Links J;let μ:=law.map (hols J);let η:=graphHaar E
 letI:IsProbabilityMeasure μ:=(isProbabilityMeasure_map_iff (hols_meas J).aemeasurable).mpr inferInstance
 let diff:=Surface.expectation μ-Surface.expectation η
 have h:Spin.PW.graphSpan E≤diff.ker:=by
   apply Submodule.span_le.mpr;rintro _ ⟨s,rfl⟩
   apply sub_eq_zero.mpr;rw [Surface.expect_eq,Surface.expect_eq]
   rw [integral_map (hols_meas J).aemeasurable (Spin.PW.graphCoefficient E s).continuous.aestronglyMeasurable]
   exact (factor J (fun a=>Spin.PW.coefficientC (s a))).trans (integral_fintype_prod_eq_prod (fun a u=>Spin.coefficient (s a) u)).symm
 change μ=η;apply ext_of_forall_integral_eq_of_IsFiniteMeasure;intro f
 let g:C(E→SU2,ℂ):=⟨fun z=>(f z:ℂ),Complex.continuous_ofReal.comp f.continuous⟩
 have gl:g∈diff.ker:=closure_minimal h diff.isClosed_ker (Spin.PW.graph_uniform_total E g)
 have ge:Surface.expectation μ g=Surface.expectation η g:=sub_eq_zero.mp gl
 rw [Surface.expect_eq,Surface.expect_eq] at ge
 change (∫x,(f x:ℂ) ∂μ)=(∫x,(f x:ℂ) ∂η) at ge
 rw [integral_complex_ofReal,integral_complex_ofReal] at ge;exact_mod_cast ge
def graphInc (J:Finset (Arc M)):Space (Links J)→ₗᵢ[ℂ]Gauss.Hilbert M:=Lp.compMeasurePreservingₗᵢ ℂ _ (physical_product J)
theorem as_graph_wave (J:Finset (Arc M))(s:Links J→Spin.Label):wave J s=graphInc J (embed (Spin.PW.graphCoefficient (Links J) s)):=by
 apply Lp.ext;let f:=Spin.PW.graphCoefficient (Links J) s
 filter_upwards [GlobalWilson.represents (enlarged J) (gathered J f),
   Lp.coeFn_compMeasurePreserving (embed f) (physical_product J),
   (physical_product J).quasiMeasurePreserving.ae_eq_comp (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) _ f)] with x a b c
 exact a.trans (c.symm.trans b.symm)
#print axioms factor
#print axioms physical_product
#print axioms as_graph_wave
end LQG.Kinematics.Graph.ManifoldAL.SpatialPW
