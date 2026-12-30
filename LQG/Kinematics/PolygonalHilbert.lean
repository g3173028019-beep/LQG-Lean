import LQG.Kinematics.ProductCylinderHilbert
import LQG.Kinematics.EmbeddedPolygonalGraph
import LQG.Kinematics.SpinFourier
/-! The normalized matrix coefficient packets on finite embedded graphs
span a dense subspace of the full (nonseparable) polygonal AL space. The
argument uses cylinder-measurability, not Borel regularity of an
uncountable topology. Graph queries may contain overlapping edges. -/
noncomputable section
namespace LQG.Kinematics.Graph.PL
open MeasureTheory MeasureTheory.Measure
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.decEq
abbrev Atoms (J : Finset Segment) := (canonicalGrid J).Atom
abbrev GlobalH := Lp ℂ 2 law
theorem finiteMP (J : Finset Segment) : MeasurePreserving (canonicalGrid J).flat law (graphHaar (Atoms J)) := by
  simpa only [Infinite.edgeLaw,infinitePi_eq_pi,graphHaar] using (canonicalGrid J).flat_haar
def finitePull (J : Finset Segment) : Space (Atoms J) →ₗᵢ[ℂ] GlobalH :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (finiteMP J)

def sampling (J : Finset Segment) (z : Atoms J→SU2) := reconstruct J (fun k i=>z ⟨k,i⟩)
theorem sampling_meas (J : Finset Segment) : Measurable (sampling J) :=
  (measurable_reconstruct J).comp (measurable_pi_iff.mpr (fun k => measurable_pi_iff.mpr (fun i=>measurable_pi_apply (⟨k,i⟩ : Atoms J))))
theorem sampling_correct (J : Finset Segment) :
    J.restrict =ᵐ[law] sampling J ∘ (canonicalGrid J).flat := pointwise_reconstruct law law_collinear J

abbrev Mode := (J : Finset Segment) × (Atoms J→Spin.Label)
def wave (q : Mode) : GlobalH := finitePull q.1 (Spin.PW.state _ q.2)
def waves := Submodule.span ℂ (Set.range wave)

theorem finite_contained (J : Finset Segment) (v : Space (Atoms J)) : finitePull J v ∈ waves.topologicalClosure := by
  let M := waves.topologicalClosure.comap (finitePull J).toLinearMap
  have inc : Submodule.span ℂ (Set.range (Spin.PW.state (Atoms J))) ≤ M := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,rfl⟩
    exact waves.le_topologicalClosure (Submodule.subset_span ⟨⟨J,p⟩,rfl⟩)
  have closed : IsClosed (M:Set (Space (Atoms J))) := waves.isClosed_topologicalClosure.preimage (finitePull J).continuous
  exact Submodule.topologicalClosure_minimal _ inc closed (Spin.PW.state_total (Atoms J) (show v∈⊤ from trivial))

theorem cylinder_pull (J:Finset Segment) (T:Set (J→SU2)) (m:MeasurableSet T) :
    indicatorConstLp 2 (m.cylinder J) (measure_ne_top law _) (1:ℂ) =
    finitePull J (indicatorConstLp 2 (sampling_meas J m) (measure_ne_top (graphHaar _) _) (1:ℂ)) := by
  let f := indicatorConstLp 2 (sampling_meas J m) (measure_ne_top (graphHaar _) _) (1:ℂ)
  have hf : ⇑f =ᵐ[graphHaar (Atoms J)] (sampling J ⁻¹' T).indicator (fun _=> (1:ℂ)) := indicatorConstLp_coeFn
  have hq := (finiteMP J).quasiMeasurePreserving.ae_eq_comp hf
  have hp := Lp.coeFn_compMeasurePreserving f (finiteMP J)
  have hc : ⇑(indicatorConstLp 2 (m.cylinder J) (measure_ne_top law _) (1:ℂ)) =ᵐ[law]
    (cylinder J T).indicator (fun _=> (1:ℂ)) := indicatorConstLp_coeFn
  apply Lp.ext
  filter_upwards [hc,hp,hq,sampling_correct J] with x hx hy hz hr
  change _ = (Lp.compMeasurePreserving _ (finiteMP J) f) x
  rw [hx,hy,hz]
  change (cylinder J T).indicator (fun _=> (1:ℂ)) x = (sampling J ⁻¹' T).indicator (fun _=> (1:ℂ)) ((canonicalGrid J).flat x)
  change J.restrict x = sampling J ((canonicalGrid J).flat x) at hr
  by_cases h : J.restrict x ∈ T
  · exact (Set.indicator_of_mem (show x ∈ cylinder J T from h) _).trans
      (Set.indicator_of_mem (show (canonicalGrid J).flat x ∈ sampling J ⁻¹' T from by change sampling J ((canonicalGrid J).flat x) ∈ T; rwa [← hr]) (fun _ => (1:ℂ))).symm
  · exact (Set.indicator_of_notMem (show x ∉ cylinder J T from h) _).trans
      (Set.indicator_of_notMem (show (canonicalGrid J).flat x ∉ sampling J ⁻¹' T from by change sampling J ((canonicalGrid J).flat x) ∉ T; rwa [← hr]) (fun _ => (1:ℂ))).symm

theorem packets_total : waves.topologicalClosure=⊤ := by
  rw [← waves.isClosed_topologicalClosure.submodule_topologicalClosure_eq]
  apply LQG.Kinematics.Cyl.total_of_cylinders
  intro S h
  obtain ⟨J,T,m,rfl⟩ := (mem_measurableCylinders S).mp h
  rw [cylinder_pull J T m]
  exact finite_contained _ _

#print axioms cylinder_pull
#print axioms packets_total
end LQG.Kinematics.Graph.PL
