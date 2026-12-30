import LQG.Kinematics.AnalyticMeshManifoldRealPathRelations
import LQG.Kinematics.AnalyticMeshManifoldCoordinateRecovery
import LQG.Kinematics.ProductCylinderHilbert
/-! Pinned ordinary-real bridge: a finite family of genuinely independent
real analytic manifold arcs has *normalized product matrix Haar* joint
law, even if its ambient query graph inserts arbitrary extra marks.
General continuous finite holonomy cylinders are total in the resulting
Hilbert space on the product sigma-algebra (no separability assumption on
the index set). -/
noncomputable section
namespace LQG.Kinematics.Graph.ManifoldAL.ArcMarginals
open Set MeasureTheory MeasureTheory.Measure
open LQG.Kinematics.AnalyticMesh LQG.Kinematics.AnalyticMesh.ManifoldReal
open WilsonMatrix.HiddenLink (quaternion)
open GeneralAnalyticAL (cube tupleQuat transported toMove quat_injective)
open HaarCircuit (Tuple pack)
variable {M:Type} [TopologicalSpace M][T2Space M][ChartedSpace Three M]
theorem tuple_injective (n:ℕ):Function.Injective (tupleQuat n):=by
 induction n with
 | zero=>intro x y _;exact Subsingleton.elim _ _
 | succ n ih=>intro x y eq;exact Prod.ext (quat_injective (congrArg Prod.fst eq)) (ih (congrArg Prod.snd eq))
def readTuple {I:Type}(f:I→SU2):(ps:List I)→(cube ps.length).Config
 | []=>()
 | a::ps=>(f a,readTuple f ps)
theorem codedTuple {I:Type}(ps:List I)(f:I→SU2):tupleQuat _ (readTuple f ps)=pack (quaternion∘f) ps:=by
 induction ps with
 | nil=>rfl
 | cons a ps ih=>exact Prod.ext rfl ih
theorem measurable_tuple {A I:Type}[MeasurableSpace A](f:I→A→SU2)(hf:∀i,Measurable (f i))(ps:List I):
 Measurable (fun x=>readTuple (fun i=>f i x) ps):=by
 induction ps with
 | nil=>exact measurable_const
 | cons i ps ih=>exact (hf i).prodMk ih
abbrev Native (J:Finset (Arc M)):=AtlasGeom.QueryArc (edges J)
theorem real_representative (J:Finset (Arc M))(e:Native J):∃i:J,i.val.edge=e.val:=by
 obtain ⟨a,mem,eq⟩:=List.mem_map.mp e.property;exact ⟨⟨a,Finset.mem_toList.mp mem⟩,eq⟩
def original (J:Finset (Arc M))(e:Native J):J:=Classical.choose (real_representative J e)
theorem represents (J:Finset (Arc M))(e:Native J):(original J e).val.edge=e.val:=Classical.choose_spec (real_representative J e)
def picked (J:Finset (Arc M))(ps:List (Native J))(A:Arc M→SU2):(cube ps.length).Config:=readTuple (fun e=>A (original J e).val) ps
theorem actual_independence (J:Finset (Arc M))(ps:List (Native J))(sep:ps.Pairwise AtlasGeom.noShared):
 MeasurePreserving (picked J ps) law (cube ps.length).law:=by
 obtain ⟨c,control⟩:=AtlasGeom.independent_arc_circuit (mesh J) ps sep
 let partial:=(fun A:J→SU2=>readTuple (fun e=>A (original J e)) ps)
 have meas:Measurable partial:=measurable_tuple _ (fun e=>measurable_pi_apply (original J e)) ps
 have eq:partial ∘ (chart J).observe=(toMove c).project:=by
   funext x;apply tuple_injective
   rw [transported];change tupleQuat _ (readTuple _ ps)=_;rw [codedTuple,control]
   apply HaarCircuit.pack_on;intro e _
   change quaternion ((chart J).observe x (original J e))=_
   rw [evaluated_chart,represents]
 have joint:MeasurePreserving partial (chart J).law (cube ps.length).law:=by
   constructor
   · exact meas
   · change ((chart J).edges.law.map (chart J).observe).map partial=_
     rw [Measure.map_map meas (chart J).meas,eq];exact (toMove c).preserves.map_eq
 exact joint.comp (actual_marginals J)
abbrev Hilbert (M:Type) [TopologicalSpace M][T2Space M][ChartedSpace Three M]:=Lp ℂ 2 (law (M:=M))
def inc (J:Finset (Arc M)):Lp ℂ 2 (chart J).law→ₗᵢ[ℂ]Hilbert M:=Lp.compMeasurePreservingₗᵢ ℂ _ (actual_marginals J)
def packet (J:Finset (Arc M))(f:C(J→SU2,ℂ)):Hilbert M:=inc J (ContinuousMap.toLp 2 (chart J).law ℂ f)
def cylinders:Submodule ℂ (Hilbert M):=Submodule.span ℂ {u|∃J f,packet J f=u}
theorem indicator (J:Finset (Arc M)){V:Set (J→SU2)}(h:MeasurableSet V):
 indicatorConstLp 2 (h.cylinder J) (measure_ne_top law _) (1:ℂ)=inc J (indicatorConstLp 2 h (measure_ne_top (chart J).law _) (1:ℂ)):=by
 let F:=indicatorConstLp 2 h (measure_ne_top (chart J).law _) (1:ℂ)
 have s:⇑F=ᵐ[(chart J).law] V.indicator (fun _=>(1:ℂ)):=indicatorConstLp_coeFn
 have t:⇑(indicatorConstLp 2 (h.cylinder J) (measure_ne_top law _) (1:ℂ))=ᵐ[law] (MeasureTheory.cylinder J V).indicator (fun _=>(1:ℂ)):=indicatorConstLp_coeFn
 apply Lp.ext;filter_upwards [t,Lp.coeFn_compMeasurePreserving F (actual_marginals J),(actual_marginals J).quasiMeasurePreserving.ae_eq_comp s] with x ht hx hs
 refine ht.trans (Eq.trans ?_ (hs.symm.trans hx.symm))
 change (MeasureTheory.cylinder J V).indicator (fun _=>(1:ℂ)) x=V.indicator (fun _=>(1:ℂ)) (J.restrict x)
 by_cases b:J.restrict x∈V
 · rw [Set.indicator_of_mem b,Set.indicator_of_mem (show x∈MeasureTheory.cylinder J V from b)]
 · rw [Set.indicator_of_notMem b,Set.indicator_of_notMem (show x∉MeasureTheory.cylinder J V from b)]
theorem total:(cylinders (M:=M)).topologicalClosure=⊤:=by
 rw [←cylinders.isClosed_topologicalClosure.submodule_topologicalClosure_eq]
 apply LQG.Kinematics.Cyl.total_of_cylinders
 intro S h;obtain ⟨J,V,m,rfl⟩:=(mem_measurableCylinders S).mp h;rw [indicator J m]
 let C:=ContinuousMap.toLp 2 (chart J).law ℂ (E:=ℂ)
 have s:Set.range C⊆(inc J) ⁻¹' (cylinders.topologicalClosure:Set (Hilbert M)):=by
   rintro _ ⟨f,rfl⟩;exact cylinders.le_topologicalClosure (Submodule.subset_span ⟨J,f,rfl⟩)
 exact (closure_minimal s (cylinders.isClosed_topologicalClosure.preimage (inc J).continuous)) ((ContinuousMap.toLp_denseRange (p:=2) ℂ (chart J).law ℂ (by simp)) _)
#print axioms actual_independence
#print axioms total
end LQG.Kinematics.Graph.ManifoldAL.ArcMarginals
