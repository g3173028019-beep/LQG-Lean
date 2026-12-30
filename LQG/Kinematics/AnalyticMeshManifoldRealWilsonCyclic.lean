import LQG.Kinematics.AnalyticMeshManifoldRealGaussProjector
import LQG.Kinematics.AnalyticMeshRealWilsonComponents
/-! Pinned Mathlib. On a general real-analytic-arc three-manifold AL law,
Wilson polynomials applied to the constant vacuum have dense span in
the complete generalized-Gauss-invariant L² space. The proof uses finite
physical endpoints, not a mythical normalized Lebesgue density for all
connections or a simultaneous almost-sure intersection of path identities.
This is cyclicity of kinematic multiplication observables, not a statement
about Dirac observables or the physical Hamiltonian. -/
noncomputable section
namespace LQG.Kinematics.Graph.ManifoldAL.GlobalWilson
open Set MeasureTheory
open LQG.Kinematics.AnalyticMesh.ManifoldReal
open ArcMarginals (packet)
variable {M:Type}[TopologicalSpace M][T2Space M][ChartedSpace Three M]
def pull (J:Finset (Arc M))(f:C(ComponentWilson.Image (graph J),ℂ)):C(J→SU2,ℂ):=f.comp (ComponentWilson.π (graph J))
def vectors:Submodule ℂ (Gauss.Hilbert M):=Submodule.span ℂ {u|∃(J:Finset (Arc M))(p:ComponentWilson.polynomial (graph J)),packet J (pull J p)=u}
theorem polynomial_fixed (J:Finset (Arc M))(f:C(ComponentWilson.Image (graph J),ℂ)):packet J (pull J f)∈fixed:=by
 apply invariant_packet;intro A g
 exact congrArg f ((ComponentWilson.eq_iff (graph J) A ((graph J).gauge g A)).2 ⟨g,rfl⟩).symm
theorem contained:vectors (M:=M)≤fixed:=by
 apply Submodule.span_le.mpr;rintro _ ⟨J,p,rfl⟩;exact polynomial_fixed J p
theorem approximates (J:Finset (Arc M))(f:C(J→SU2,ℂ)):fixed.starProjection (packet J f)∈vectors.topologicalClosure:=by
 rw [project];obtain ⟨y,eq⟩:=ComponentWilson.descend (graph J) _ ((graph J).gaussMean_invariant f)
 let Φ:=(fun p:C(ComponentWilson.Image (graph J),ℂ)=>packet J (pull J p))
 have c:Continuous Φ:=(packed J).continuous.comp (ContinuousMap.continuous_precomp (ComponentWilson.π (graph J)))
 have z:Φ y∈closure (vectors (M:=M):Set (Gauss.Hilbert M)):=
   c.map_mem_closure (ComponentWilson.dense (graph J) y) (fun p h=>Submodule.subset_span ⟨J,⟨p,h⟩,rfl⟩)
 change packet J (y.comp (ComponentWilson.π (graph J)))∈_ at z;rw [eq] at z;exact z
theorem cyclic:(vectors (M:=M)).topologicalClosure=fixed:=by
 apply le_antisymm
 · exact (closure_minimal (show (vectors:Set (Gauss.Hilbert M))⊆fixed from contained) closed_fixed)
 · let P:Gauss.Hilbert M→L[ℂ]Gauss.Hilbert M:=fixed.starProjection
   let T:=vectors.topologicalClosure.comap P.toLinearMap
   have t:IsClosed (T:Set (Gauss.Hilbert M)):=vectors.isClosed_topologicalClosure.preimage P.continuous
   have a:ArcMarginals.cylinders≤T:=by
     apply Submodule.span_le.mpr
     rintro _ ⟨J,f,rfl⟩;exact approximates J f
   have b:ArcMarginals.cylinders.topologicalClosure≤T:=closure_minimal (show (ArcMarginals.cylinders:Set (Gauss.Hilbert M))⊆T from a) t
   rw [ArcMarginals.total] at b
   intro u h
   have mem:P u∈vectors.topologicalClosure:=b (show u∈⊤ from trivial)
   simpa only [P,Submodule.starProjection_eq_self_iff.mpr h] using mem
#print axioms approximates
#print axioms cyclic
end LQG.Kinematics.Graph.ManifoldAL.GlobalWilson
