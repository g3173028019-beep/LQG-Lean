import LQG.Kinematics.FullAnalyticDiffSurfaceCovariance
import LQG.Kinematics.ProductCylinderHilbert
/-! Continuous finite holonomy cylinders, using their real joint
marginal and no independence assumption for overlapping arcs, are total
even though the full configuration product need not be second countable. -/
noncomputable section
namespace LQG.Kinematics.Graph.AnalyticLines.Cylinders
open Set MeasureTheory
set_option backward.isDefEq.respectTransparency false
def project (J:Finset Arc) (A:Connection) (j:J):SU2:=A j.val
theorem proj_meas (J:Finset Arc):Measurable (project J):=measurable_pi_iff.mpr (fun j=>measurable_pi_apply _)
def marginal (J:Finset Arc):Measure (J→SU2):=law.map (project J)
instance finite_marginal (J:Finset Arc):IsProbabilityMeasure (marginal J):=(Measure.isProbabilityMeasure_map_iff (proj_meas J).aemeasurable).mpr inferInstance
theorem projected (J:Finset Arc):MeasurePreserving (project J) law (marginal J):=⟨proj_meas J,rfl⟩
def inc (J:Finset Arc):Lp ℂ 2 (marginal J)→ₗᵢ[ℂ]Hilbert:=Lp.compMeasurePreservingₗᵢ ℂ _ (projected J)
def packet (J:Finset Arc) (f:C(J→SU2,ℂ)):Hilbert:=inc J (ContinuousMap.toLp 2 (marginal J) ℂ f)
theorem represents (J:Finset Arc) (f:C(J→SU2,ℂ)):⇑(packet J f)=ᵐ[law] f ∘ project J:=
  (Lp.coeFn_compMeasurePreserving _ (projected J)).trans ((projected J).quasiMeasurePreserving.ae_eq_comp (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) _ f))
theorem projected_indicator (J:Finset Arc) {V:Set (J→SU2)} (m:MeasurableSet V):
    indicatorConstLp 2 (m.cylinder J) (measure_ne_top law _) (1:ℂ)=inc J (indicatorConstLp 2 m (measure_ne_top (marginal J) _) (1:ℂ)):=by
  let f:=indicatorConstLp 2 m (measure_ne_top (marginal J) _) (1:ℂ)
  have k:⇑f=ᵐ[marginal J] V.indicator (fun _=>(1:ℂ)):=indicatorConstLp_coeFn
  have g:⇑(indicatorConstLp 2 (m.cylinder J) (measure_ne_top law _) (1:ℂ))=ᵐ[law] (MeasureTheory.cylinder J V).indicator (fun _=>(1:ℂ)):=indicatorConstLp_coeFn
  apply Lp.ext;filter_upwards [g,Lp.coeFn_compMeasurePreserving f (projected J),(projected J).quasiMeasurePreserving.ae_eq_comp k] with w hw x y
  refine hw.trans (Eq.trans ?_ (y.symm.trans x.symm))
  change (MeasureTheory.cylinder J V).indicator (fun _=>(1:ℂ)) w=V.indicator (fun _=>(1:ℂ)) (project J w)
  by_cases z:project J w∈V
  · rw [Set.indicator_of_mem z,Set.indicator_of_mem (show w∈MeasureTheory.cylinder J V from z)]
  · rw [Set.indicator_of_notMem z,Set.indicator_of_notMem (show w∉MeasureTheory.cylinder J V from z)]
def waves:Submodule ℂ Hilbert:=Submodule.span ℂ {u|∃J f,packet J f=u}
theorem total:waves.topologicalClosure=⊤:=by
  rw [←waves.isClosed_topologicalClosure.submodule_topologicalClosure_eq]
  apply LQG.Kinematics.Cyl.total_of_cylinders;intro S hs
  obtain ⟨J,V,m,rfl⟩:=(mem_measurableCylinders S).mp hs
  rw [projected_indicator J m]
  let C:=ContinuousMap.toLp 2 (marginal J) ℂ (E:=ℂ)
  have sub:Set.range C⊆(inc J) ⁻¹' (waves.topologicalClosure:Set Hilbert):=by
    rintro _ ⟨f,rfl⟩;exact waves.le_topologicalClosure (Submodule.subset_span ⟨J,f,rfl⟩)
  have all:=closure_minimal sub (waves.isClosed_topologicalClosure.preimage (inc J).continuous)
  exact all ((ContinuousMap.toLp_denseRange (p:=2) ℂ (marginal J) ℂ (by simp)) _)
#print axioms projected_indicator
#print axioms total
end LQG.Kinematics.Graph.AnalyticLines.Cylinders
